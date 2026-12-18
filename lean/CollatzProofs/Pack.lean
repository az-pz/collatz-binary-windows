module

public import CollatzProofs.Codes

/-! Encode adjacent records with one initial multiplier. After each record,
the odd count updates that multiplier; no independence between records is
required. Averaging over the initial residue costs at most `q` in log score. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real
variable {q B L a r : ℕ}

def renew (q m : ℕ) (w : Pair) := (m * 3^ones q w.2) % 2^q

namespace Source
variable (s : Source B L)

lemma first_piece (z : Choices B) (j q n : ℕ) (le : q ≤ n) :
    cut q (s.record n z j) = s.record q z j := by
  simp only [record, cell, cut, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)]

lemma later_pieces (z : Choices B) (j a r : ℕ) :
    cell (r*(a*L)) (s.record ((r+1)*(a*L)) z j) (a*L) =
      s.record (r*(a*L)) z (j+a) := by
  have h : a*L + r*(a*L) ≤ (r+1)*(a*L) := by rw [Nat.succ_mul]; omega
  unfold record
  rw [show cell ((r+1)*(a*L)) (s.pair z) (j*L) =
    cut ((r+1)*(a*L)) (advance (j*L) (s.pair z)) by rfl, cell_cut _ h,
    Nat.add_mul, show cell (r*(a*L)) (s.pair z) (j*L+a*L) =
      cell (r*(a*L)) (advance (j*L) (s.pair z)) (a*L) by simp only [cell, advance_add]]

lemma mult_renew (z : Choices B) (j a : ℕ) :
    renew (a*L) (s.mult (a*L) z j) (s.record (a*L) z j) = s.mult (a*L) z (j+a) := by
  have e : ones (a*L) (run (j*L) (s.start z) % 2^(a*L)) =
      ones (a*L) (run (j*L) (s.start z)) := ones_mod (Nat.mod_modEq _ _)
  simp only [renew, mult, record, cell, cut, advance, pair, multiplier, e, Nat.mod_mul_mod,
    Nat.add_mul, ones_add, pow_add, mul_assoc]

end Source

namespace Code

def pack (Q : ℕ → Code q) : ℕ → ℕ → Pair → ℝ
  | 0, _, _ => 1
  | r+1, m, w => (Q m).weight (cut q w) * pack Q r (renew q m (cut q w)) (cell (r*q) w q)

lemma pack_pos (Q : ℕ → Code q) (r m : ℕ) (w : Pair) : 0 < pack Q r m w := by
  induction r generalizing m w with
  | zero => simp [pack]
  | succ r ih => rw [pack]; exact mul_pos ((Q m).pos _) (ih _ _)

lemma pack_total (Q : ℕ → Code q) (r m : ℕ) :
    ∑ w ∈ box (r*q), pack Q r m w ≤ mass (r*q) := by
  induction r generalizing m with
  | zero => simp [box, pack, mass]
  | succ r ih =>
    have b (u : Pair) (_ : u ∈ box q) :
        ∑ v ∈ box (r*q), (Q m).weight u * pack Q r (renew q m u) v ≤
          (Q m).weight u * mass (r*q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih _) ((Q m).pos _).le
    have h := sum_le_sum b
    rw [← sum_mul] at h
    have e := sum_box_split q (r*q) (fun u v => (Q m).weight u * pack Q r (renew q m u) v)
    have ht := h.trans (mul_le_mul_of_nonneg_right (Q m).total (mass_pos _).le)
    simp only [pack, Nat.succ_mul, add_comm (r*q) q]
    rw [e]
    exact ht.trans_eq (by unfold mass; rw [pow_add]; ring)

def mixed (Q : ℕ → Code q) (r : ℕ) : Code (r*q) where
  weight w := (∑ m ∈ range (2^q), pack Q r m w) / (2:ℝ)^q
  pos w := div_pos (sum_pos (fun m _ => pack_pos Q r m w)
    (nonempty_range_iff.mpr (by positivity))) (by positivity)
  total := by
    rw [sum_divide, div_le_iff₀ (by positivity), sum_comm]
    have h := sum_le_sum (s := range (2^q)) (fun m _ => pack_total Q r m)
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm ((2:ℝ)^q) (mass (r*q))] at h
    exact h

def reading (Q : ℕ → Code q) (s : Source B L) (z : Choices B) (j : ℕ) :=
  log ((Q (s.mult q z j)).weight (s.record q z j))

private lemma read_pack (Q : ℕ → Code (a*L)) (s : Source B L) (r : ℕ) (z : Choices B) (j : ℕ) :
    log (pack Q r (s.mult (a*L) z j) (s.record (r*(a*L)) z j)) =
      ∑ i ∈ range r, reading Q s z (j+i*a) := by
  induction r generalizing j with
  | zero => simp [pack]
  | succ r ih =>
    rw [pack, log_mul ((Q _).pos _).ne' (pack_pos _ _ _ _).ne',
      s.first_piece _ _ _ _ (by rw [Nat.succ_mul]; omega), s.mult_renew, s.later_pieces, ih,
      sum_range_succ', add_comm]
    simp only [Nat.succ_mul, zero_mul, add_zero, reading, add_assoc, add_comm a ( _ * a)]

private lemma read_mixed (Q : ℕ → Code (a*L)) (s : Source B L) (r : ℕ)
    (z : Choices B) (j : ℕ) :
    (∑ i ∈ range r, reading Q s z (j+i*a)) - (a*L:ℕ) ≤
      log ((mixed Q r).weight (s.record (r*(a*L)) z j)) := by
  let w := s.record (r*(a*L)) z j
  let m := s.mult (a*L) z j
  have e : pack Q r m w / (2:ℝ)^(a*L) ≤ (mixed Q r).weight w :=
    div_le_div_of_nonneg_right (single_le_sum (f := fun i => pack Q r i w)
      (fun i _ => (pack_pos _ _ _ _).le) (mem_range.mpr (Nat.mod_lt _ (by positivity)))) (by positivity)
  have l := log_le_log (div_pos (pack_pos _ _ _ _) (by positivity)) e
  rw [log_div (pack_pos _ _ _ _).ne' (by positivity), log_pow] at l
  rw [← read_pack]
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (show log 2 ≤ 1 by linarith [log2_bounds])) _) l

private lemma avg_sum {Ω : Type} (E : Finset Ω) (B r : ℕ) (f : ℕ → Ω → ℕ → ℝ) :
    avg E B (fun z j => ∑ i ∈ range r, f i z j) =
      ∑ i ∈ range r, avg E B (f i) := by
  induction r with
  | zero => simp [avg]
  | succ r ih => simp only [sum_range_succ, avg_add, ih]

private lemma reading_abs (Q : ℕ → Code q) (s : Source B L)
    (smooth : ∀ m w, 1/2 ≤ (Q m).weight w) (hq : 0 < q) (z : Choices B) (j : ℕ) :
    |reading Q s z j| ≤ 2*q := by
  unfold reading
  refine abs_le.mpr ⟨?_, (Q _).upper (cut_mem _ _)⟩
  have l := log_le_log (by norm_num : (0:ℝ)<1/2)
    (smooth (s.mult q z j) (s.record q z j))
  rw [log_div (by norm_num) (by norm_num), log_one] at l
  have eq : (1:ℝ) ≤ q := by exact_mod_cast hq
  linarith [log2_bounds]

lemma mixed_score (Q : ℕ → Code (a*L)) (s : Source B L) (E : Finset (Choices B))
    (hs : E.Nonempty) (hb : 0 < B) (smooth : ∀ m w, 1/2 ≤ (Q m).weight w)
    (hq : 0 < a*L) {γ : ℝ} (ratio : 2 ≤ γ*r) (edge : 8*r*a ≤ γ*B) :
    r * (conditionedScore Q s E - γ*(a*L)) ≤ (mixed Q r).score s E := by
  let q := a*L
  let f := reading Q s
  let g (i : ℕ) (z : Choices B) (j : ℕ) := f z (j+i*a)
  have shift (i : ℕ) (hi : i ∈ range r) :
      conditionedScore Q s E - γ*q/2 ≤ avg E B (g i) := by
    have h1 : (↑(i*a):ℝ) ≤ (r:ℝ)*a := by
      exact_mod_cast Nat.mul_le_mul_right a (mem_range.mp hi).le
    have le : 8*(↑(i*a):ℝ) ≤ γ*B := by linarith
    have h : -(γ*q/2) ≤ avg E B (fun z j => g i z j - f z j) := by
      apply avg_lower hs hb
      intro z _
      rw [sum_sub_distrib]
      have t := translate (f z) B (i*a) (reading_abs Q s smooth hq z)
      unfold g
      linarith only [t, mul_le_mul_of_nonneg_right le (Nat.cast_nonneg q)]
    rw [avg_sub] at h
    change avg E B f - _ ≤ _
    linarith
  have hsum := sum_le_sum shift
  rw [sum_const, card_range, nsmul_eq_mul, ← avg_sum] at hsum
  have bound : avg E B (fun z j => (∑ i ∈ range r, g i z j) - (q:ℝ)) ≤ (mixed Q r).score s E :=
    avg_mono fun z _ j _ => read_mixed Q s r z j
  rw [avg_sub, avg_const hs hb] at bound
  have c : (a:ℝ)*L = q := by simp [q]
  rw [c]
  linarith only [bound, hsum, mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg q)]

end Code
end Collatz.Digits
