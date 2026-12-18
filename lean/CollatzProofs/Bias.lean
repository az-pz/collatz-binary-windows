module

public import CollatzProofs.Windows

/-! A common bias on a large family also gives a gain on the switched
records. The error from translating a finite range is charged at its ends. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real

lemma abs_sum (f : ℕ → ℝ) {C : ℝ} (n : ℕ) (bound : ∀ i, |f i| ≤ C) :
    |∑ i ∈ range n, f i| ≤ n*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range n) fun i _ => bound i)

lemma translate (f : ℕ → ℝ) {C : ℝ} (n t : ℕ) (bound : ∀ i, |f i| ≤ C) :
    (∑ i ∈ range n, f i) - 2*t*C ≤ ∑ i ∈ range n, f (i+t) := by
  have e := sum_range_add f t n
  rw [add_comm t n, sum_range_add f n t] at e
  have h1 := abs_le.mp (abs_sum f t bound)
  have h2 := abs_le.mp (abs_sum (fun i => f (n+i)) t (fun _ => bound _))
  simp only [add_comm t] at e
  linarith

private lemma groups (f : ℕ → ℝ) (j a L : ℕ) :
    (∑ i ∈ range (a*L), f (j*L+i)) =
      ∑ r ∈ range a, ∑ i ∈ range L, f ((j+r)*L+i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp only [add_mul, add_assoc]

variable {B L k q a : ℕ} {τ δ : ℝ}

namespace Test
variable (T : Test k)

def Biased (s : Source B L) (E : Finset (Choices B)) (τ : ℝ) : Prop :=
  ∀ z ∈ E, 8*τ*B*L ≤ ∑ i ∈ range (B*L), T.score (s.pair z) i

lemma interior_abs (q : ℕ) (w : Pair) : |T.interior q w| ≤ (q:ℝ) := by
  have h := abs_sum (T.score w) (q-k) (C := 1) (fun _ => T.bound _)
  rw [mul_one] at h
  exact h.trans (Nat.cast_le.mpr (Nat.sub_le _ _))

private lemma trim (q j : ℕ) (w : Pair) :
    (∑ i ∈ range q, T.score w (j+i)) - k ≤ T.interior q (cell q w j) := by
  have e : T.interior q (cell q w j) = ∑ i ∈ range (q-k), T.score w (j+i) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold score
    rw [show cell q w j = cut q (advance j w) by rfl, cell_cut _ (by omega)]
    simp only [cell, advance_add]
  rw [e]
  have h := sum_range_add (fun i => T.score w (j+i)) (q-k) (q-(q-k))
  rw [Nat.add_sub_of_le (Nat.sub_le q k)] at h
  have u := (abs_le.mp (abs_sum (fun i => T.score w (j+(q-k+i))) (q-(q-k))
    (C := 1) (fun _ => T.bound _))).2
  have l : ((q-(q-k):ℕ):ℝ) ≤ k := by exact_mod_cast (show q-(q-k) ≤ k by omega)
  linarith

private lemma original (s : Source B L) (E : Finset (Choices B))
    (hs : E.Nonempty) (hb : 0 < B) (bad : T.Biased s E τ)
    (ends : 2*(a:ℝ) ≤ τ*B) (trimCost : (k:ℝ) ≤ τ*(a*L)) :
    6*τ*(a*L) ≤ avg E B (fun z j => T.interior (a*L) (s.record (a*L) z j)) := by
  apply avg_lower hs hb
  intro z hz
  let f := T.score (s.pair z)
  let F (j : ℕ) := ∑ i ∈ range L, f (j*L+i)
  have bound (j : ℕ) : |F j| ≤ L := by
    simpa only [mul_one] using abs_sum (fun i => f (j*L+i)) L (C := 1) (fun _ => T.bound _)
  have h0 : 8*τ*B*L ≤ ∑ j ∈ range B, F j := by
    have e := groups f 0 B L
    simp only [zero_mul, zero_add] at e
    exact (bad z hz).trans_eq e
  have each (r : ℕ) (hr : r ∈ range a) :
      7*τ*B*L ≤ ∑ j ∈ range B, F (j+r) := by
    have le := translate F B r bound
    have ra : (r:ℝ) ≤ a := Nat.cast_le.mpr (mem_range.mp hr).le
    have h : 2*(r:ℝ) ≤ τ*B := by linarith
    linarith only [h0, le, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)]
  have all := sum_le_sum each
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at all
  have rem (j : ℕ) (_ : j ∈ range B) :
      (∑ r ∈ range a, F (j+r)) - k ≤ T.interior (a*L) (s.record (a*L) z j) := by
    have e := T.trim (a*L) (j*L) (s.pair z)
    rw [groups _ j a L] at e
    exact e
  have endLoss := sum_le_sum rem
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at endLoss
  linarith only [all, endLoss, mul_le_mul_of_nonneg_left trimCost (Nat.cast_nonneg B)]

theorem switched_gain (s : Source B L) (E : Finset (Choices B))
    (hs : E.Nonempty) (hb : 0 < B) (hl : 0 < L) (hk : 0 < k) (ha : 0 < a)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (small : 6*δ ≤ τ) (dense : Dense E a δ) (bad : T.Biased s E τ)
    (ends : 2*(a:ℝ) ≤ τ*B) (trimCost : (k:ℝ) ≤ τ*(a*L)) :
    3*(τ^2/k)*(a*L) ≤ avg E B (fun z j => log ((T.predictor hk (a*L) ht ht').weight
      (s.record (a*L) (flip z j) j))) := by
  let q := a*L
  let f (z : Choices B) (j : ℕ) := T.interior q (s.record q z j)
  let g (z : Choices B) (j : ℕ) := f (flip z j) j
  have loc : Local a (fun z j => f z j - g z j) := by
    intro z z' j h
    dsimp only [g, f, q]
    rw [s.record_local h, s.record_local (h.flip_at j)]
  have hq : 0 < q := Nat.mul_pos ha hl
  have cost := flip_avg hs hb ha hd hd' dense _ loc (show 0 < 2*(q:ℝ) by positivity)
    (by
      intro z j _
      exact (abs_sub _ _).trans (by
        unfold g f
        linarith [T.interior_abs q (s.record q z j), T.interior_abs q (s.record q (flip z j) j)]))
    (by intro z j _; simp [g])
  rw [avg_sub, show (q:ℝ) = (a:ℝ)*L by simp [q]] at cost
  have orig : 6*τ*(a*L) ≤ avg E B f := T.original s E hs hb bad ends trimCost
  have gain : 5*τ*(a*L) ≤ avg E B g := by
    linarith only [orig, cost, mul_le_mul_of_nonneg_right small (show 0 ≤ (a:ℝ)*L by positivity)]
  let W := T.predictor hk q ht ht'
  let val (z : Choices B) (j : ℕ) := log (W.weight (s.record q (flip z j) j))
  have comp : avg E B (fun z j => τ*g z j - q*(2*τ^2)) ≤
      avg E B (fun z j => (k:ℝ) * val z j) :=
    avg_mono fun z _ j _ => T.predictor_gain hk q ht ht' _
  rw [avg_sub, avg_mul, avg_const hs hb, avg_mul, show (q:ℝ) = (a:ℝ)*L by simp [q]] at comp
  change 3*(τ^2/k)*(a*L) ≤ avg E B val
  have kp : 0 < (k:ℝ) := by positivity
  field_simp
  linarith only [comp, mul_le_mul_of_nonneg_left gain ht.le]

end Test
end Collatz.Digits
