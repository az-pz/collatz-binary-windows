module

public import CollatzProofs.LogGap

/-! Effective constants for both asymptotic statements. The uniform
bound uses `M = 1` as a parameter, not as the order of the rotation. -/

@[expose] public section
namespace Collatz
open Real

private lemma geom_upper (n : ℕ) : geom alpha n + 2 ≤ 3 * alpha^n := by
  induction n with
  | zero => norm_num [geom]
  | succ n ih =>
    rw [geom, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih alpha_pos.le, alpha_bounds.1]

private lemma change_base {x : ℝ} (hx : 2 ≤ x) : logb alpha x ≤ 2 * logb 2 x := by
  have p := log_pos (show 1 < x by linarith)
  have p2 := log_pos (by norm_num : (1:ℝ) < 2)
  have pa := log_pos (show 1 < alpha by linarith [alpha_bounds])
  have h := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ alpha^2 by nlinarith [alpha_bounds.1])
  rw [log_pow] at h
  norm_num at h
  unfold logb
  field_simp
  linarith only [h]

private lemma effective {P M d : ℕ} {A : ℝ} (hp : 2 ≤ P) (hm : 0 < M)
    (size : A < 9 + 14.3 * logb 2 P)
    (bound : (P:ℝ) < M*((A+1+M*(alpha*d/2))*geom alpha (d/M))) :
    (M:ℝ) * (logb alpha P - logb alpha (logb 2 P) - logb alpha (100*(M:ℝ)^3)) < d := by
  have a1 : 1 < alpha := by linarith [alpha_bounds]
  have ap := alpha_pos
  have p2 : (2:ℝ) ≤ P := by exact_mod_cast hp
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have mp : 0 < (M:ℝ) := by positivity
  let u := logb 2 P
  have lu : 1 ≤ u := by
    rw [← log_two_self]
    exact (logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr p2
  have up : 0 < u := by linarith
  by_cases big : (M:ℝ) * logb alpha P ≤ d
  · have lp : 0 < logb alpha (100*(M:ℝ)^3) :=
      logb_pos a1 (by linarith [one_le_pow₀ m1 (n := 3)])
    have l := logb_nonneg a1 lu
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) mp) big
  have small : (d:ℝ) ≤ M * (2*u) := le_trans (le_of_not_ge big)
    (mul_le_mul_of_nonneg_left (change_base p2) mp.le)
  have sub : alpha*d/2 ≤ (d:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right (show alpha ≤ 2 by linarith [alpha_bounds])
      (Nat.cast_nonneg d)]
  have h1 : u ≤ (M:ℝ)^2*u := le_mul_of_one_le_left up.le (one_le_pow₀ m1)
  have sz : A < 9+14.3*u := size
  have coef : A+1+M*(alpha*d/2) ≤ 27*(M:ℝ)^2*u := by
    linarith only [h1, sz, lu, mul_le_mul_of_nonneg_left (sub.trans small) mp.le]
  have geo : geom alpha (d/M) ≤ 3*alpha^(d/M) := by linarith [geom_upper (d/M)]
  have h : (P:ℝ) < 100*(M:ℝ)^3*u*alpha^(d/M) := calc
    _ < _ := bound
    _ ≤ (M:ℝ)*(27*(M:ℝ)^2*u * (3*alpha^(d/M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul coef geo (geom_pos ap _).le (by positivity)) mp.le
    _ ≤ _ := by linarith only [show 0 ≤ (M:ℝ)^3*u*alpha^(d/M) by positivity]
  have l := logb_lt_logb a1 (by positivity) h
  have self : logb alpha alpha = 1 := div_self (log_pos a1).ne'
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, self, mul_one] at l
  have rem : (M:ℝ)*((d/M:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d M
  change (M:ℝ) * (logb alpha P - logb alpha u - logb alpha (100*(M:ℝ)^3)) < d
  linarith only [mul_lt_mul_of_pos_left l mp, rem]

namespace Cycle
variable {P : ℕ} (c : Cycle 1 P)

theorem uniform_growth {h : ℕ} (hp : 0 < h) (ht : h < P) (sep : Separation P c.odds) :
    logb alpha P - logb alpha (logb 2 P) - logb alpha 100 < c.distance h := by
  have size : c.height 0 < 9 + 14.3 * logb 2 P := by simpa using c.height_bound sep
  have l := effective (d := c.distance h) (by omega : 2 ≤ P) (by decide : 0 < 1)
    size (by simpa using c.all_shifts hp ht)
  simpa using l

theorem order_growth {h : ℕ} (hp : 0 < h) (ht : h < P) (sep : Separation P c.odds) :
    (order P h:ℝ) * (logb alpha P - logb alpha (logb 2 P) -
      logb alpha (100*(order P h:ℝ)^3)) < c.distance h := by
  let M := order P h
  have pos : 0 < M := lt_trans (by decide) (c.order_gt hp ht)
  have size : c.height 0 < 9 + 14.3 * logb 2 P := by simpa using c.height_bound sep
  apply effective (by omega) pos size
  have prod : (M:ℝ) * P.gcd h = P := by
    exact_mod_cast (show M * P.gcd h = P from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  have b := mul_lt_mul_of_pos_left (c.order_bound hp ht) (Nat.cast_pos.mpr pos : 0 < (M:ℝ))
  rw [prod] at b
  refine b.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (geom_pos alpha_pos _).le) (by positivity))
  have pp := alpha_pos
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.div_le_self M 2)) (by positivity)) _

end Cycle
end Collatz
