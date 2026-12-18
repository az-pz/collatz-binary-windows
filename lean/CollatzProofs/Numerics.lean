module

public import CollatzProofs.LogGap

/-! Exact finite certificates for rotations. No floating-point computations
or external verification ranges are built into these proofs. -/

@[expose] public section
namespace Collatz
open Real

private lemma approx :
    1 / 2^86 < 8573543875303 / 5409303924479 - alpha ∧
    8573543875303 / 5409303924479 - alpha < 1 / 5409303924479^2 := by
  have l2 := log_pos (by norm_num : (1:ℝ) < 2)
  unfold alpha logb
  constructor <;> field_simp <;> linarith [log2_bounds, log3_bounds]

/-- A determinant of two distinct fractions has absolute value at least one. -/
lemma rational_gap {p r : ℕ} (r0 : 0 < r) (hr : r < 5409303924479)
    (hl : (r:ℝ) * alpha < p) :
    (r:ℝ) / 2^86 < (p:ℝ) - r * alpha := by
  have hr' : (r:ℝ) < 5409303924479 := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by positivity
  have le : 8573543875303 * r ≤ 5409303924479 * p := by
    by_contra! hn
    have e : 5409303924479 * (p:ℝ) + 1 ≤ 8573543875303 * (r:ℝ) := by exact_mod_cast hn
    linarith only [hl, hr', e, mul_lt_mul_of_pos_left approx.2 rp]
  have le' : 8573543875303 * (r:ℝ) ≤ 5409303924479 * (p:ℝ) := by exact_mod_cast le
  linarith only [le', mul_lt_mul_of_pos_left approx.1 rp]

set_option maxHeartbeats 1200000 in
private lemma geom44 : geom alpha 44 < 1715000000 := by
  exact lt_of_le_of_lt (geom_mono alpha_pos alpha_bounds.2.le le_rfl) (by norm_num [geom])

set_option maxHeartbeats 1200000 in
private lemma geom42 : geom alpha 42 < 683000000 := by
  exact lt_of_le_of_lt (geom_mono alpha_pos alpha_bounds.2.le le_rfl) (by norm_num [geom])

private lemma log_estimate {p : ℝ} (hp : 5409303924479 ≤ p) :
    logb 2 p ≤ 43 + 2 * (p / 5409303924479) := by
  have pp : 0 < p := by linarith
  have h := log_le_sub_one_of_pos (show 0 < p / 5409303924479 by positivity)
  rw [log_div pp.ne' (by norm_num)] at h
  have hV := logb_lt_logb (by norm_num : (1:ℝ) < 2) (by norm_num)
    (by norm_num : (5409303924479:ℝ) < 2^43)
  rw [logb_pow, log_two_self] at hV
  have l2 := log_pos (by norm_num : (1:ℝ) < 2)
  unfold logb at hV ⊢
  rw [div_lt_iff₀ l2] at hV
  rw [div_le_iff₀ l2]
  norm_num at hV
  linarith [mul_pos pp (show 0 < 2 * log 2 - 1 by linarith [log2_bounds])]

namespace Cycle
variable {P : ℕ} (c : Cycle 1 P)

theorem moderate_height (hp : P < 5409303924479) : c.height 0 ≤ 85 := by
  have g := c.period_gap
  have e := rational_gap c.odds_pos (c.odds_lt.trans hp) g.1
  have vp := c.positive 0
  have op := c.odds_pos
  have le : (c.v 0:ℝ) < 2^85 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (c.odds:ℝ) by positivity)
    norm_num at g
    linarith [mul_lt_mul_of_pos_left e (show 0 < (c.v 0:ℝ) by positivity)]
  have ln : c.v 0 < 2^85 := by exact_mod_cast le
  have hn : (c.v 0:ℝ) + 1 ≤ 2^85 := by exact_mod_cast (show c.v 0 + 1 ≤ 2^85 from ln)
  have l := (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mpr hn
  rw [logb_pow, log_two_self] at l
  simpa [height] using l

private lemma threshold (oddCount : 137500000000 < c.odds)
    (sep : 5409303924479 ≤ P → Separation P c.odds) :
    (c.height 0 + 36) * 1715000000 < P ∧
    (c.height 0 + 68) * 1366000000 < P := by
  have hodd : (137500000000:ℝ) < c.odds := by exact_mod_cast oddCount
  have hP : (217000000000:ℝ) < P := by
    nlinarith [c.period_gap.1, alpha_bounds.1]
  by_cases h : P < 5409303924479
  · constructor <;> linarith [c.moderate_height h]
  · have h' : (5409303924479:ℝ) ≤ P := by exact_mod_cast le_of_not_gt h
    have hh := c.height_bound (sep (le_of_not_gt h))
    simp only [Nat.cast_one, logb_one, zero_add] at hh
    constructor <;> linarith [log_estimate h']

private lemma small_rotation {h : ℕ} (hp : 0 < h) (hlt : h < P) (hd : c.distance h ≤ 44) :
    (P:ℝ) < (c.height 0 + 36) * 1715000000 := by
  have h44 : (c.distance h:ℝ) ≤ 44 := by exact_mod_cast hd
  have h0 := c.height_nonneg 0
  have hα := alpha_pos
  have l : c.height 0 + 1 + alpha * c.distance h / 2 ≤ c.height 0 + 36 := by
    nlinarith [alpha_bounds.2]
  have r := (geom_mono alpha_pos le_rfl hd).trans geom44.le
  exact (c.all_shifts hp hlt).trans_le (mul_le_mul l r (geom_pos alpha_pos _).le (by positivity))

private lemma half_rotation (he : P % 2 = 0) (hd : c.distance (P/2) ≤ 84) :
    (P:ℝ) < (c.height 0 + 68) * 1366000000 := by
  have hP := c.periodPos
  have hp : 0 < P/2 := by omega
  have hlt : P/2 < P := by omega
  have eq : 2 * (P/2) = P := by omega
  have eg : P.gcd (P/2) = P/2 := Nat.gcd_eq_right ⟨2, by omega⟩
  have eo : order P (P/2) = 2 := by
    unfold order
    rw [eg]
    exact Nat.div_eq_of_eq_mul_left hp eq.symm
  have b := c.order_bound hp hlt
  rw [eg, eo, show 2/2 = (1:ℕ) by decide, Nat.cast_one, one_mul] at b
  have d : (c.distance (P/2):ℝ) ≤ 84 := by exact_mod_cast hd
  have h0 := c.height_nonneg 0
  have hα := alpha_pos
  have l : c.height 0 + 1 + alpha * c.distance (P/2) / 2 ≤ c.height 0 + 68 := by
    nlinarith [alpha_bounds.2]
  have r := (geom_mono alpha_pos le_rfl (show c.distance (P/2)/2 ≤ 42 by omega)).trans geom42.le
  have half := b.trans_le (mul_le_mul l r (geom_pos alpha_pos _).le (by positivity))
  have eq' : (2:ℝ) * (↑(P/2) : ℝ) = P := by exact_mod_cast eq
  linarith

/-- The large odd count is an external premise (Hercher, Corollary 29,
subject to the computational cutoff). Separation is used only in the large range. -/
theorem rotation_bounds (oddCount : 137500000000 < c.odds)
    (sep : 5409303924479 ≤ P → Separation P c.odds) :
    (∀ h, 0 < h → h < P → 46 ≤ c.distance h) ∧
    (P % 2 = 0 → 86 ≤ c.distance (P/2)) := by
  obtain ⟨a, b⟩ := c.threshold oddCount sep
  constructor
  · intro h hp hlt
    have ev := c.distance_even h
    by_contra! hn
    exact (c.small_rotation hp hlt (by omega)).not_ge a.le
  · intro he
    have ev := c.distance_even (P/2)
    by_contra! hn
    exact (c.half_rotation he (by omega)).not_ge b.le

theorem moderate_rotation_bounds (oddCount : 137500000000 < c.odds)
    (small : P < 5409303924479) :
    (∀ h, 0 < h → h < P → 46 ≤ c.distance h) ∧
    (P % 2 = 0 → 86 ≤ c.distance (P/2)) :=
  c.rotation_bounds oddCount fun h => (small.not_ge h).elim

end Cycle
end Collatz
