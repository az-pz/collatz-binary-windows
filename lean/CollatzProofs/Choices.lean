module

public import CollatzProofs.Bets

/-! Arbitrary two-way choices in each block. A local test and its switched
version have close averages on any set of sufficiently small log deficit.
The switch does not need to preserve that set. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real
variable {B L a : ℕ}

abbrev Choices (B : ℕ) := Fin B → Bool

def flip (z : Choices B) (j : ℕ) : Choices B :=
  fun i => if i.val = j then !(z i) else z i

@[simp] lemma flip_twice (z : Choices B) (j : ℕ) : flip (flip z j) j = z := by
  funext i
  by_cases h : i.val = j <;> simp [flip, h]

def Same (n : ℕ) (z z' : Choices B) : Prop := ∀ i : Fin B, i.val < n → z i = z' i

lemma same_flip (z : Choices B) {n j : ℕ} (h : n ≤ j) : Same n (flip z j) z := by
  intro i hi
  simp [flip, (hi.trans_le h).ne]

lemma Same.flip_at {z w : Choices B} {n : ℕ} (h : Same n z w) (j : ℕ) :
    Same n (flip z j) (flip w j) := by
  intro i hi
  simp [flip, h i hi]

lemma Same.shorten {z w : Choices B} {m n : ℕ} (h : Same n z w) (l : m ≤ n) :
    Same m z w := fun i hi => h i (hi.trans_le l)

def Local (a : ℕ) (f : Choices B → ℕ → ℝ) : Prop :=
  ∀ z z' j, Same (j+a) z z' → f z j = f z' j

def Dense (E : Finset (Choices B)) (a : ℕ) (δ : ℝ) : Prop :=
  (a:ℝ) * (B*log 2 - log E.card) ≤ δ^2 * B

private lemma flip_fair (f : Choices B → ℕ → ℝ) (loc : Local a f)
    (anti : ∀ z j, j < B → f (flip z j) j = -f z j) (t : ℝ) : Fair univ a B t f := by
  intro j hj I sep
  let g (z : Choices B) := f z j * ∏ i ∈ I, (1+t*f z i)
  have invol : Function.Involutive (fun z : Choices B => flip z j) := fun z => flip_twice z j
  have h (z : Choices B) : g (flip z j) = - g z := by
    unfold g
    rw [anti z j hj, neg_mul]
    congr 2
    exact prod_congr rfl fun i hi => by rw [loc _ _ _ (same_flip z (sep i hi))]
  have e : ∑ z, -g z = ∑ z, g z :=
    Fintype.sum_equiv (Function.Involutive.toPerm _ invol) _ _ fun z => (h z).symm
  rw [sum_neg_distrib] at e
  change (∑ z, g z) = 0
  linarith

private lemma flip_avg_one {E : Finset (Choices B)} (hs : E.Nonempty) (hb : 0 < B)
    (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (dense : Dense E a δ)
    (f : Choices B → ℕ → ℝ) (loc : Local a f) (hf : ∀ z j, j < B → |f z j| ≤ 1)
    (anti : ∀ z j, j < B → f (flip z j) j = -f z j) : avg E B f ≤ 3*δ := by
  have ep := card_pos.mpr hs
  have h z := bet_gain (f := f) ha hd hd' z (hf z)
  have weight : ∑ z ∈ E, bet a B δ f z ≤ (2:ℝ)^B := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun i _ _ => (h i).1.le)
    rw [bet_fair ha (flip_fair f loc anti δ)]
    simp [Choices]
  have logs := log_sum_bound E (bet a B δ f) ((2:ℝ)^B / E.card) (by positivity)
    (fun z _ => (h z).1) (by rw [mul_div_cancel₀ _ (by positivity)]; exact weight)
  rw [log_div (by positivity) (by positivity), log_pow] at logs
  have l := sum_le_sum (s := E) fun i _ => (h i).2
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_sum] at l
  unfold Dense at dense
  rw [avg, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [l, mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg E.card)]

theorem flip_avg {E : Finset (Choices B)} (hs : E.Nonempty) (hb : 0 < B)
    (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (dense : Dense E a δ)
    (f : Choices B → ℕ → ℝ) (loc : Local a f) {C : ℝ} (hc : 0 < C)
    (hf : ∀ z j, j < B → |f z j| ≤ C)
    (anti : ∀ z j, j < B → f (flip z j) j = -f z j) : avg E B f ≤ 3*δ*C := by
  have h := flip_avg_one hs hb ha hd hd' dense (fun z j => (1/C)*f z j)
    (fun z z' j e => congrArg ((1/C) * ·) (loc z z' j e))
    (fun z j l => by
      rw [one_div, ← div_eq_inv_mul, abs_div, abs_of_pos hc, div_le_one hc]
      exact hf z j l)
    (fun z j l => by rw [anti z j l, mul_neg])
  rwa [avg_mul, one_div, ← div_eq_inv_mul, div_le_iff₀ hc] at h

structure Source (B L : ℕ) where
  A : ℕ
  D : ℕ
  odd : D%2 = 1
  low : Fin B → ℕ
  high : Fin B → ℕ
  distinct : ∀ i, low i < high i
  fits : ∀ i, high i < 2^L

namespace Source
variable (s : Source B L)

def digit (z : Choices B) (i : Fin B) := if z i then s.high i else s.low i
def input (z : Choices B) := ∑ i : Fin B, 2^(i.val*L) * s.digit z i
def start (z : Choices B) := s.A + s.D * s.input z

lemma digit_lt (z : Choices B) (i : Fin B) : s.digit z i < 2^L := by
  unfold digit
  split
  · exact s.fits i
  · exact (s.distinct i).trans (s.fits i)

lemma input_lt (z : Choices B) : s.input z < 2^(B*L) := by
  have e (n : ℕ) : (∑ i ∈ range n, 2^(i*L)*(2^L-1)) + 1 = 2^(n*L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.succ_mul, pow_add, Nat.mul_sub_left_distrib, mul_one]
      have h := Nat.le_mul_of_pos_right (2^(n*L)) (show 0 < 2^L by positivity)
      omega
  have sub : s.input z ≤ ∑ i : Fin B, 2^(i.val*L)*(2^L-1) := by
    apply sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    have := s.digit_lt z i
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^(i*L)*(2^L-1))] at sub
  have := e B
  omega

private lemma part_mod {z z' : Choices B} {n : ℕ} (I : Finset (Fin B))
    (h : ∀ i ∈ I, i.val < n → z i = z' i) :
    (∑ i ∈ I, 2^(i.val*L)*s.digit z i) ≡ (∑ i ∈ I, 2^(i.val*L)*s.digit z' i)
      [MOD 2^(n*L)] := by
  induction I using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    apply Nat.ModEq.add _ (ih fun j hj => h j (mem_insert_of_mem hj))
    by_cases l : i.val < n
    · simp only [digit, h _ (mem_insert_self _ _) l]; exact Nat.ModEq.refl _
    · have d := pow_dvd_pow 2 (Nat.mul_le_mul_right L (le_of_not_gt l))
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d _)).symm

lemma input_mod {z z' : Choices B} {n : ℕ} (h : Same n z z') :
    s.input z ≡ s.input z' [MOD 2^(n*L)] :=
  s.part_mod univ fun i _ => h i

theorem input_injective : Function.Injective s.input := by
  intro z z' he
  have agree (n : ℕ) : Same n z z' := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases l : i.val < n
      · exact ih i l
      have atn : i.val = n := by omega
      have h := s.part_mod (n := n+1) (z := z) (z' := z') (univ.erase i) (by
        intro j hj lt
        have ne : j.val ≠ i.val := fun e => (mem_erase.mp hj).1 (Fin.ext e)
        exact ih j (by omega))
      have full : s.input z ≡ s.input z' [MOD 2^((n+1)*L)] := he ▸ Nat.ModEq.refl _
      unfold input at full
      rw [← sum_erase_add _ (fun j => 2^(j.val*L)*s.digit z j) (mem_univ i),
        ← sum_erase_add _ (fun j => 2^(j.val*L)*s.digit z' j) (mem_univ i)] at full
      have e := h.add_left_cancel full
      rw [atn, Nat.succ_mul, pow_add] at e
      have same := (Nat.ModEq.mul_left_cancel' (by positivity) e).eq_of_lt_of_lt
        (s.digit_lt z i) (s.digit_lt z' i)
      have lt := s.distinct i
      cases a : z i <;> cases b : z' i <;> simp [digit, a, b] at same ⊢ <;> omega
  exact funext fun i => agree B i i.isLt

theorem start_injective : Function.Injective s.start := by
  intro z z' h
  have odd := s.odd
  exact s.input_injective (Nat.mul_left_cancel (show 0 < s.D by omega) (Nat.add_left_cancel h))

lemma start_mod {z z' : Choices B} {n : ℕ} (h : Same n z z') :
    s.start z ≡ s.start z' [MOD 2^(n*L)] :=
  ((s.input_mod h).mul_left s.D).add_left s.A

lemma switch (z : Choices B) {j : ℕ} (hj : j < B) :
    ∃ d, 0 < d ∧ d < 2^L ∧
      (s.input (flip z j) = s.input z + 2^(j*L)*d ∨
       s.input z = s.input (flip z j) + 2^(j*L)*d) := by
  let a : Fin B := ⟨j, hj⟩
  have other : ∑ i ∈ univ.erase a, 2^(i.val*L)*s.digit (flip z j) i =
      ∑ i ∈ univ.erase a, 2^(i.val*L)*s.digit z i := by
    apply sum_congr rfl
    intro i hi
    have he : i.val ≠ j := fun e => (mem_erase.mp hi).1 (Fin.ext e)
    simp [digit, flip, he]
  have lt := s.distinct a
  have cap := s.fits a
  let d := s.high a - s.low a
  have gap : 2^(j*L)*s.high a = 2^(j*L)*s.low a + 2^(j*L)*d := by
    rw [← Nat.left_distrib, Nat.add_sub_of_le lt.le]
  refine ⟨d, Nat.sub_pos_of_lt lt, by unfold d; omega, ?_⟩
  unfold input
  rw [← sum_erase_add _ (fun i => 2^(i.val*L)*s.digit (flip z j) i) (mem_univ a),
    ← sum_erase_add _ (fun i => 2^(i.val*L)*s.digit z i) (mem_univ a), other]
  have ea : a.val = j := rfl
  cases hz : z a <;> simp only [digit, flip, ea, hz, ↓reduceIte, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, gap, add_assoc] <;> simp

end Source
end Collatz.Digits
