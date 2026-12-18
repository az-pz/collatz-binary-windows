module

public import CollatzProofs.Price
public import CollatzProofs.Bias

/-! Codes are positive weights of average at most one on a pair of windows.
With a known multiplier, a switched predictor improves an existing code.
Keeping half the weight uniform bounds losses at the edge of the sample. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real

def mass (q : ℕ) : ℝ := 2^q * 2^q

lemma mass_pos (q : ℕ) : 0 < mass q := by unfold mass; positivity

lemma mass_card (q : ℕ) : ((box q).card:ℝ) = mass q := by simp [mass]

structure Code (q : ℕ) where
  weight : Pair → ℝ
  pos : ∀ w, 0 < weight w
  total : ∑ w ∈ box q, weight w ≤ mass q

namespace Code
variable {q B L : ℕ} (C : Code q) (P : Signal q)

def flat (q : ℕ) : Code q where
  weight _ := 1
  pos _ := by norm_num
  total := by simp [mass]

lemma upper {w : Pair} (h : w ∈ box q) : log (C.weight w) ≤ 2*q := by
  have le := (single_le_sum (f := C.weight) (fun w _ => (C.pos w).le) h).trans C.total
  have l := log_le_log (C.pos _) le
  unfold mass at l
  rw [log_mul (by positivity) (by positivity), log_pow] at l
  linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log2_bounds]) (Nat.cast_nonneg q)]

def score (s : Source B L) (E : Finset (Choices B)) :=
  avg E B (fun z j => log (C.weight (s.record q z j)))

lemma score_cap (s : Source B L) (E : Finset (Choices B)) (hs : E.Nonempty) (hb : 0 < B) :
    C.score s E ≤ 2*q := by
  rw [← avg_const hs hb (2*q)]
  exact avg_mono fun _ _ _ _ => C.upper (cut_mem _ _)

def raw (L m : ℕ) (w : Pair) := C.weight w * P.transfer L m w

lemma raw_nonneg (L m : ℕ) (w : Pair) : 0 ≤ C.raw P L m w :=
  mul_nonneg (C.pos w).le (P.transfer_nonneg L m w)

def price (L : ℕ) : Price q where
  weight m := (∑ w ∈ box q, C.raw P L m w) / mass q
  nonneg m := div_nonneg (sum_nonneg fun w _ => C.raw_nonneg P L m w) (mass_pos q).le
  total := by
    rw [sum_divide, div_le_iff₀ (mass_pos _), sum_comm]
    have bound (w : Pair) (_ : w ∈ box q) :
        ∑ m ∈ range (2^q), C.raw P L m w ≤ C.weight w * 2^q := by
      unfold raw
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (P.transfer_total _ _) (C.pos _).le
    have b := sum_le_sum bound
    rw [← sum_mul] at b
    rw [mul_comm ((2:ℝ)^q) (mass q)]
    exact b.trans (mul_le_mul_of_nonneg_right C.total (by positivity))

def conditional (L m : ℕ) : Code q where
  weight w := (1 + C.raw P L m w / (1+(C.price P L).weight m)) / 2
  pos w := by
    have := C.raw_nonneg P L m w
    have := (C.price P L).nonneg m
    positivity
  total := by
    have p := (C.price P L).nonneg m
    have h : (∑ w ∈ box q, C.raw P L m w) / (1+(C.price P L).weight m) ≤ mass q := by
      rw [div_le_iff₀ (by positivity), mul_add]
      change _ ≤ _ + mass q * ((∑ w ∈ box q, C.raw P L m w) / mass q)
      rw [mul_div_cancel₀ _ (mass_pos q).ne']
      linarith [mass_pos q]
    rw [sum_divide, sum_add_distrib, sum_divide, sum_const, nsmul_eq_mul, mass_card]
    linarith

lemma smooth (L m : ℕ) (w : Pair) : 1/2 ≤ (C.conditional P L m).weight w := by
  have := C.raw_nonneg P L m w
  have := (C.price P L).nonneg m
  change 1/2 ≤ (1 + C.raw P L m w / (1+(C.price P L).weight m)) / 2
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by norm_num)

private lemma charge_log (hl : 0 < L) : log (Signal.charge L) + log 2 ≤ 4*L := by
  unfold Signal.charge
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  have l : (1:ℝ) ≤ L := by exact_mod_cast hl
  nlinarith [log2_bounds.2]

lemma conditional_point (s : Source B L) (hl : 0 < L) (z : Choices B) {j : ℕ} (hj : j < B) :
    log (C.weight (s.record q z j)) + log (P.weight (s.record q (flip z j) j)) - 4*L -
        (C.price P L).fee (s.mult q z j) ≤
      log ((C.conditional P L (s.mult q z j)).weight (s.record q z j)) := by
  let w := s.record q z j
  let m := s.mult q z j
  let y := P.weight (s.record q (flip z j) j)
  let b := 1 + (C.price P L).weight m
  have hb : 0 < b := add_pos_of_pos_of_nonneg one_pos ((C.price P L).nonneg _)
  have hp : 0 < y := P.pos _
  have hc := C.pos w
  have hd := Signal.charge_pos L
  have he : C.weight w * (y / Signal.charge L) / b / 2 ≤ (C.conditional P L m).weight w := by
    change _ ≤ (1 + C.raw P L m w / b) / 2
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply le_add_of_nonneg_of_le zero_le_one
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.transfer_hit s z hj) hc.le) hb.le
  have g := log_le_log (by positivity) he
  rw [log_div (by positivity) (by norm_num), log_div (by positivity) hb.ne',
    log_mul hc.ne' (by positivity), log_div hp.ne' hd.ne'] at g
  change log (C.weight w) + log y - 4*L - log b ≤ log ((C.conditional P L m).weight w)
  linarith only [g, charge_log hl]

def conditionedScore (Q : ℕ → Code q) (s : Source B L) (E : Finset (Choices B)) :=
  avg E B (fun z j => log ((Q (s.mult q z j)).weight (s.record q z j)))

lemma conditional_gain (s : Source B L) (E : Finset (Choices B))
    (hs : E.Nonempty) (hb : 0 < B) (hl : 0 < L) (γ : ℝ)
    (strong : 3*γ*q ≤ avg E B (fun z j => log (P.weight (s.record q (flip z j) j))))
    (cheap : avg E B (fun z j => (C.price P L).fee (s.mult q z j)) ≤ 10*L+γ*q/2)
    (wide : 28*(L:ℝ) ≤ γ*q) :
    C.score s E + 2*γ*q ≤ conditionedScore (C.conditional P L) s E := by
  have h := avg_mono (s := E) (B := B) (f := fun z j =>
      log (C.weight (s.record q z j)) + log (P.weight (s.record q (flip z j) j)) - 4*L -
        (C.price P L).fee (s.mult q z j))
    (g := fun z j => log ((C.conditional P L (s.mult q z j)).weight (s.record q z j)))
    (fun z _ j hj => C.conditional_point P s hl z hj)
  rw [avg_sub, avg_sub, avg_add, avg_const hs hb] at h
  unfold score conditionedScore
  linarith only [h, strong, cheap, wide]

end Code
end Collatz.Digits
