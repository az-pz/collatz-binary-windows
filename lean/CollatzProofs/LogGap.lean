module

public import CollatzProofs.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The cycle product, quantitative bounds on the minimum, and the
denominator obstruction. `Separation` is a hypothesis, not an axiom. -/

@[expose] public section
namespace Collatz
open Real Finset

set_option maxHeartbeats 1500000 in
lemma log2_bounds :
    0.693147180559945309417232121458 < log 2 ∧
    log 2 < 0.693147180559945309417232121459 := by
  have h := abs_le.mp (sum_range_sub_log_div_le (x := 1/3) (by norm_num) 34)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
lemma log3_bounds :
    1.098612288668109691395245236922 < log 3 ∧
    log 3 < 1.098612288668109691395245236923 := by
  have h := abs_le.mp (sum_range_sub_log_div_le (x := 1/2) (by norm_num) 54)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

lemma alpha_bounds : 1.58 < alpha ∧ alpha < 1.585 := by
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  unfold alpha logb
  rw [lt_div_iff₀ lp, div_lt_iff₀ lp]
  constructor <;> linarith [log2_bounds, log3_bounds]

/-- The instance of Lagarias, *Ternary expansions of powers of 2*,
Lemma 2.2(1), needed for a given period and odd count. -/
def Separation (P r : ℕ) : Prop :=
  1 / (1200 * (P:ℝ) ^ (14.3:ℝ)) ≤ |logb 3 2 - (r:ℝ) / P|

namespace Cycle
variable {q P : ℕ} (c : Cycle q P)

lemma height_nonneg (i : ℕ) : 0 ≤ c.height i := by
  have := c.positive i
  exact logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ c.v i + q by omega))

theorem distance_pos {h : ℕ} (hp : 0 < h) (hlt : h < P) :
    0 < c.distance h := by
  by_contra! hz
  have hf := c.forward h hlt 0
  simp only [Nat.zero_add, Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div,
    zero_mul, add_zero] at hf
  have hh := c.positive h
  have h0 := c.positive 0
  have le : (c.v h:ℝ) + q ≤ (c.v 0:ℝ) + q :=
    (logb_le_logb (by norm_num) (by positivity) (by positivity)).mp hf
  have e : c.v h + q ≤ c.v 0 + q := by exact_mod_cast le
  exact c.primitive h hp hlt (le_antisymm (by omega) (c.minimum h))

lemma min_odd : c.bit 0 = 1 := by
  have h := c.minimum 1
  rw [show 1 = 0 + 1 by rfl, c.next] at h
  have hp := c.positive 0
  unfold step at h
  unfold bit
  split at h <;> omega

lemma odds_pos : 0 < c.odds := by
  have h := count_mono c.bit 0 (show 1 ≤ P from c.periodPos)
  rw [show 1 = 0 + 1 by rfl, count_succ, count_zero, Nat.zero_add, Nat.zero_add, c.min_odd] at h
  exact h

private noncomputable def err (i : ℕ) : ℝ :=
  (log (c.v (i+1)) - log (c.v i)) + log 2 - (c.bit i:ℝ) * log 3

private lemma err_bound (i : ℕ) :
    0 ≤ c.err i ∧ 3 * (c.v 0:ℝ) * c.err i ≤ (c.bit i:ℝ) * q ∧
    (c.bit i = 1 → 0 < c.err i ∧ 3 * (c.v 0:ℝ) * c.err i < (c.bit i:ℝ) * q) := by
  have h := twice_step c.oddOffset (c.v i)
  rw [← c.next] at h
  have vi := c.positive i
  have vn := c.positive (i+1)
  have q0 := c.qpos
  change _ = 3 ^ c.bit i * c.v i + q * c.bit i at h
  rcases (show c.bit i = 0 ∨ c.bit i = 1 from Nat.mod_two_eq_zero_or_one _) with e | e
  · rw [e, pow_zero, one_mul, mul_zero, add_zero] at h
    have eq : (2:ℝ) * c.v (i+1) = c.v i := by exact_mod_cast h
    have he : c.err i = 0 := by
      unfold err
      rw [e, Nat.cast_zero, zero_mul]
      linarith [show log 2 + log (c.v (i+1)) = log (c.v i) by
        rw [← log_mul (by norm_num) (by positivity), eq]]
    simp [he, e]
  · rw [e, pow_one, mul_one] at h
    have eq : (2:ℝ) * c.v (i+1) = 3 * c.v i + q := by exact_mod_cast h
    have he : c.err i = log (1 + (q:ℝ) / (3 * c.v i)) := by
      have eq' : 1 + (q:ℝ) / (3 * c.v i) = 2 * (c.v (i+1):ℝ) / (3 * c.v i) := by
        rw [eq]; field_simp
      unfold err
      rw [eq', log_div (by positivity) (by positivity),
        log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
        e, Nat.cast_one]
      ring
    have hp : 1 < 1 + (q:ℝ) / (3 * c.v i) := by
      exact lt_add_of_pos_right _ (by positivity)
    have hpos : 0 < c.err i := he.symm ▸ log_pos hp
    have hu : c.err i < (q:ℝ) / (3 * c.v i) := by
      rw [he]
      linarith [log_lt_sub_one_of_pos (by positivity) hp.ne']
    have hm : 3 * (c.v 0:ℝ) * c.err i < (q:ℝ) := by
      calc
        _ ≤ 3 * (c.v i:ℝ) * c.err i := by gcongr; exact c.minimum i
        _ < _ := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hu
    rw [e, Nat.cast_one, one_mul]
    exact ⟨hpos.le, hm.le, fun _ => ⟨hpos, hm⟩⟩

/-- The telescoping sum uses all shortcut steps, but only odd inputs
contribute positive error. Multiplication avoids a division by the minimum. -/
theorem log_gap :
    0 < (P:ℝ) * log 2 - c.odds * log 3 ∧
    3 * (c.v 0:ℝ) * (P * log 2 - c.odds * log 3) < c.odds * (q:ℝ) := by
  have sum_bits : ∑ i ∈ range P, (c.bit i:ℝ) = (c.odds:ℝ) := by
    simp [odds, count]
  have sum_err : ∑ i ∈ range P, c.err i = P * log 2 - c.odds * log 3 := by
    have e : c.v P = c.v 0 := by simpa using c.periodic 0
    unfold err
    rw [sum_sub_distrib, sum_add_distrib, sum_range_sub (fun i => log (c.v i)),
      e, sub_self, zero_add, sum_const, card_range, nsmul_eq_mul, ← sum_mul, sum_bits]
  have h0 := (c.err_bound 0).2.2 c.min_odd
  have mem := mem_range.mpr c.periodPos
  rw [← sum_err]
  constructor
  · exact sum_pos' (fun i _ => (c.err_bound i).1) ⟨0, mem, h0.1⟩
  · rw [Finset.mul_sum, ← sum_bits, sum_mul]
    exact sum_lt_sum (fun i _ => (c.err_bound i).2.1) ⟨0, mem, h0.2⟩

theorem period_gap :
    (c.odds:ℝ) * alpha < P ∧
    2 * (c.v 0:ℝ) * (P - c.odds * alpha) < c.odds * (q:ℝ) := by
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  have e : ((P:ℝ) - c.odds * alpha) * log 2 = P * log 2 - c.odds * log 3 := by
    unfold alpha logb
    field_simp
  have h := c.log_gap
  rw [← e] at h
  have gp := pos_of_mul_pos_left h.1 lp.le
  refine ⟨by linarith, lt_trans ?_ h.2⟩
  have hm := c.positive 0
  have hh : 0 < 3 * log 2 - 2 := by linarith [log2_bounds]
  linarith only [mul_pos (mul_pos (Nat.cast_pos.mpr hm : 0 < (c.v 0:ℝ)) gp) hh]

theorem odds_lt : c.odds < P := by
  have ho := c.odds_pos
  have h : (c.odds:ℝ) < P := by
    nlinarith [c.period_gap.1, alpha_bounds.1, (Nat.cast_pos.mpr ho : 0 < (c.odds:ℝ))]
  exact_mod_cast h

theorem min_bound (sep : Separation P c.odds) :
    (c.v 0:ℝ) < 400 * q * (P:ℝ) ^ (14.3:ℝ) := by
  have hp := c.periodPos
  have pm : 0 < (P:ℝ) := by positivity
  have vp := c.positive 0
  have qp := c.qpos
  have l3 : 1 < log 3 := by linarith [log3_bounds]
  have l3p : 0 < log 3 := by linarith
  have gap := c.log_gap
  have eq : (logb 3 2 - (c.odds:ℝ) / P) * (P * log 3) =
      P * log 2 - c.odds * log 3 := by
    unfold logb; field_simp
  have dp : 0 < logb 3 2 - (c.odds:ℝ) / P :=
    pos_of_mul_pos_left (eq.symm ▸ gap.1) (by positivity)
  unfold Separation at sep
  rw [abs_of_pos dp] at sep
  have lo := mul_le_mul_of_nonneg_right sep (show 0 ≤ (P:ℝ) * log 3 by positivity)
  rw [eq, div_mul_eq_mul_div, one_mul] at lo
  have lo' : (P:ℝ) / (1200 * (P:ℝ) ^ (14.3:ℝ)) < P * log 2 - c.odds * log 3 :=
    lt_of_lt_of_le (div_lt_div_of_pos_right (by nlinarith) (by positivity)) lo
  have hq : (c.odds:ℝ) * q ≤ (P:ℝ) * q := by gcongr; exact c.odds_lt.le
  have l := (mul_lt_mul_of_pos_left lo' (show 0 < 3 * (c.v 0:ℝ) by positivity)).trans
    (gap.2.trans_le hq)
  field_simp at l
  linarith

theorem height_bound (sep : Separation P c.odds) :
    c.height 0 < logb 2 q + 9 + 14.3 * logb 2 P := by
  have hp := c.periodPos
  have qp := c.qpos
  have vp := c.positive 0
  have h1 := one_le_rpow (show 1 ≤ (P:ℝ) by exact_mod_cast hp) (by norm_num : (0:ℝ) ≤ 14.3)
  have hq : (q:ℝ) ≤ q * (P:ℝ) ^ (14.3:ℝ) := le_mul_of_one_le_right (by positivity) h1
  have h : (c.v 0:ℝ) + q < (q:ℝ) * 2^9 * (P:ℝ) ^ (14.3:ℝ) := by
    linarith [c.min_bound sep, (Nat.cast_pos.mpr qp : 0 < (q:ℝ))]
  have l := logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_rpow_eq_mul_logb_of_pos (by positivity), logb_pow, log_two_self] at l
  simpa [height] using l

theorem denominator {h : ℕ} (hp : 0 < h) (hlt : h < P) (sep : Separation P c.odds) :
    (P:ℝ) / geom alpha (c.distance h) - 10 - 14.3 * logb 2 P -
      alpha * c.distance h / 2 < logb 2 q := by
  have l := (div_lt_iff₀ (geom_pos alpha_pos _)).mpr (c.all_shifts hp hlt)
  linarith [c.height_bound sep]

end Cycle
end Collatz
