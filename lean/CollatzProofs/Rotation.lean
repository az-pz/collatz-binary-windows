module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-! Rotation distances of positive shortcut cycles. The period counts *all*
shortcut steps, not just the odd inputs. The offset `q = 1` is classical. -/

@[expose] public section

namespace Collatz

open Finset

def step (q x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x + q) / 2

lemma twice_step {q : ℕ} (ho : q % 2 = 1) (x : ℕ) :
    2 * step q x = 3^(x%2) * x + q * (x%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [step, h] <;> omega

lemma four_step {q : ℕ} (ho : q % 2 = 1) (x : ℕ) :
    4 * step q x + q = 3^(x%2) * (2*x+q) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [step, h] <;> omega

def count (f : ℕ → ℕ) (s n : ℕ) : ℕ := ∑ i ∈ range n, f (s+i)

@[simp] lemma count_zero (f : ℕ → ℕ) (s : ℕ) : count f s 0 = 0 := by simp [count]

lemma count_succ (f : ℕ → ℕ) (s n : ℕ) :
    count f s (n+1) = count f s n + f (s+n) := sum_range_succ _ _

lemma count_add (f : ℕ → ℕ) (s m n : ℕ) :
    count f s (m+n) = count f s m + count f (s+m) n := by
  simp only [count, sum_range_add, Nat.add_assoc]

lemma count_mono (f : ℕ → ℕ) (s : ℕ) {n m : ℕ} (h : n ≤ m) :
    count f s n ≤ count f s m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; exact Nat.zero_le _)

lemma count_period {P : ℕ} {f : ℕ → ℕ} (hp : Function.Periodic f P) (s : ℕ) :
    count f s P = count f 0 P := by
  have h := count_add f 0 s P
  have h' := count_add f 0 P s
  have e : count f P s = count f 0 s := by
    unfold count
    apply sum_congr rfl
    intro i _
    simpa only [Nat.add_comm P i, Nat.zero_add] using hp i
  rw [Nat.zero_add] at h h'
  rw [Nat.add_comm s P] at h
  omega

noncomputable def alpha : ℝ := Real.logb 2 3

lemma alpha_pos : 0 < alpha := Real.logb_pos (by norm_num) (by norm_num)

lemma log_two_self : Real.logb 2 2 = 1 := by
  exact div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))

noncomputable def geom (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a * geom a n + 1

lemma geom_sum (a : ℝ) (n : ℕ) : geom a n = ∑ j ∈ range (n+1), a^j := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, ih, sum_range_succ' (fun j => a^j) (n+1), Finset.mul_sum]
    simp [pow_succ']

lemma geom_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < geom a n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom]; positivity

lemma geom_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {i j : ℕ} (h : i ≤ j) :
    geom a i ≤ geom b j := by
  rw [geom_sum, geom_sum]
  refine le_trans (sum_le_sum (g := fun k => b^k) fun k _ => pow_le_pow_left₀ ha.le hab k) ?_
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
  intro k _ _
  exact pow_nonneg (ha.le.trans hab) k

structure Cycle (q P : ℕ) where
  v : ℕ → ℕ
  oddOffset : q % 2 = 1
  periodPos : 0 < P
  positive : ∀ i, 0 < v i
  next : ∀ i, v (i+1) = step q (v i)
  periodic : Function.Periodic v P
  minimum : ∀ i, v 0 ≤ v i
  primitive : ∀ h, 0 < h → h < P → v h ≠ v 0

namespace Cycle
variable {q P : ℕ} (c : Cycle q P)

def bit (i : ℕ) := c.v i % 2
def diff (a b t : ℕ) := if c.bit (a+t) = c.bit (b+t) then 0 else 1
def up (a b t : ℕ) := if c.bit (a+t) < c.bit (b+t) then 1 else 0
def distance (h : ℕ) := count (c.diff 0 h) 0 P
def odds := count c.bit 0 P
noncomputable def height (i : ℕ) := Real.logb 2 ((c.v i : ℝ) + q)

include c in
lemma qpos : 0 < q := by have := c.oddOffset; omega

lemma distinct (i : ℕ) {h : ℕ} (hpos : 0 < h) (hlt : h < P) :
    c.v i ≠ c.v (i+h) := by
  intro e
  have eq (k : ℕ) : c.v (i+k) = c.v (i+h+k) := by
    induction k with
    | zero => simpa using e
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc (i+h), c.next, c.next, ih]
  have lt := Nat.mod_lt i c.periodPos
  have hh := eq (P - i%P)
  have repl (a k : ℕ) : c.v (i+a+k) = c.v (i%P+a+k) := by
    have per : Function.Periodic (fun t => c.v (t+a+k)) P := by
      intro t
      simp only
      rw [show t+P+a+k = t+a+k+P by omega, c.periodic]
    exact (per.map_mod_nat i).symm
  rw [repl h, show i%P+h+(P-i%P)=h+P by omega, c.periodic] at hh
  have h0 := repl 0 (P-i%P)
  simp only [Nat.add_zero, Nat.add_sub_of_le lt.le] at h0
  apply c.primitive h hpos hlt
  have p0 : c.v P = c.v 0 := by simpa using c.periodic 0
  exact hh.symm.trans (h0.trans p0)

lemma bit_period : Function.Periodic c.bit P := fun i => by
  simp only [bit, c.periodic i]

lemma up_period (a b : ℕ) : Function.Periodic (c.up a b) P := by
  intro i
  simp only [up, ← Nat.add_assoc, c.bit_period (a+i), c.bit_period (b+i)]

lemma twice_up (a b : ℕ) : count (c.diff a b) 0 P = 2 * count (c.up a b) 0 P := by
  have hi (t : ℕ) : c.diff a b t + c.bit (b+t) = 2 * c.up a b t + c.bit (a+t) := by
    unfold diff up bit
    split_ifs <;> omega
  have hs := sum_congr (s₁ := range P) rfl (fun t _ => hi t)
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at hs
  have hcount : count (c.diff a b) 0 P + count c.bit b P =
      2 * count (c.up a b) 0 P + count c.bit a P := by simpa [count] using hs
  rw [count_period c.bit_period b, count_period c.bit_period a] at hcount
  omega

lemma distance_even (h : ℕ) : c.distance h % 2 = 0 := by
  rw [distance, c.twice_up]; omega

include c in
private lemma step_ratio (x y d : ℕ) (hh : 4*y+q ≤ 3^d * (4*x+q)) :
    4*step q y+q ≤ 3^(d + (if x%2 < y%2 then 1 else 0)) * (4*step q x+q) := by
  have hq : q ≤ 3^d*q := Nat.le_mul_of_pos_left q (by positivity)
  have hs : 2*y+q ≤ 3^d*(2*x+q) := by nlinarith
  have he : y%2 + d ≤ d + (if x%2 < y%2 then 1 else 0) + x%2 := by split <;> omega
  rw [four_step c.oddOffset, four_step c.oddOffset]
  calc
    _ ≤ 3^(y%2)*(3^d*(2*x+q)) := by gcongr
    _ = 3^(y%2+d)*(2*x+q) := by rw [pow_add, Nat.mul_assoc]
    _ ≤ 3^(d+(if x%2 < y%2 then 1 else 0)+x%2)*(2*x+q) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
    _ = _ := by rw [pow_add _ _ (x%2), Nat.mul_assoc]

private lemma ratio_walk (a b s : ℕ) (start : c.v (b+s) ≤ c.v (a+s)) (n : ℕ) :
    4*c.v (b+(s+n))+q ≤ 3^count (c.up a b) s n * (4*c.v (a+(s+n))+q) := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [count_succ, ← Nat.add_assoc s n 1, ← Nat.add_assoc b, ← Nat.add_assoc a,
      c.next, c.next]
    exact c.step_ratio _ _ _ ih

private lemma ratio_at (a b s : ℕ) (start : c.v (b+s) ≤ c.v (a+s))
    (hs : s ≤ P) (t : ℕ) :
    4*c.v (b+t)+q ≤ 3^(count (c.diff a b) 0 P/2) * (4*c.v (a+t)+q) := by
  let u := t%P
  let k := if s ≤ u then u-s else u+P-s
  have hu : u < P := Nat.mod_lt _ c.periodPos
  have hk : k ≤ P := by unfold k; split <;> omega
  have eq (z : ℕ) : c.v (z+(s+k)) = c.v (z+t) := by
    have per : Function.Periodic (fun n => c.v (z+n)) P := by
      intro i
      simp only [← Nat.add_assoc, c.periodic (z+i)]
    have hw : c.v (z+u) = c.v (z+t) := per.map_mod_nat t
    by_cases l : s ≤ u
    · rw [show s+k=u by unfold k; split <;> omega, hw]
    · rw [show s+k=u+P by unfold k; split <;> omega, ← Nat.add_assoc, c.periodic, hw]
  have hb := c.ratio_walk a b s start k
  rw [eq b, eq a] at hb
  have huppa := count_mono (c.up a b) s hk
  rw [count_period (c.up_period a b)] at huppa
  rw [c.twice_up, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) huppa))

private lemma height_shift {i j d : ℕ}
    (h : 4*c.v j+q ≤ 3^d*(4*c.v i+q)) :
    c.height j ≤ c.height i + d * alpha := by
  have hq : q ≤ 3^d*q := Nat.le_mul_of_pos_left q (by positivity)
  have hp : c.v j + q ≤ 3^d*(c.v i+q) := by nlinarith
  have hpr : (c.v j:ℝ)+q ≤ (3:ℝ)^d*((c.v i:ℝ)+q) := by exact_mod_cast hp
  have hi := c.positive i
  have hj := c.positive j
  have l := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).2 hpr
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at l
  unfold height alpha
  linarith

theorem forward (h : ℕ) (hlt : h < P) (i : ℕ) :
    c.height (i+h) ≤ c.height i + (c.distance h : ℝ)/2 * alpha := by
  have e : c.v (h+(P-h)) ≤ c.v (0+(P-h)) := by
    rw [Nat.add_sub_of_le hlt.le]
    have p0 : c.v P = c.v 0 := by simpa using c.periodic 0
    rw [p0]; exact c.minimum _
  have l := c.height_shift (c.ratio_at 0 h (P-h) e (by omega) i)
  rw [Nat.add_comm h i, Nat.zero_add] at l
  have div : ((c.distance h/2:ℕ):ℝ) = (c.distance h:ℝ)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (c.distance_even h)))
  rw [← div]
  exact l

theorem backward (h : ℕ) (i : ℕ) :
    c.height i ≤ c.height (i+h) + (c.distance h : ℝ)/2 * alpha := by
  have e : c.v (0+0) ≤ c.v (h+0) := c.minimum _
  have l := c.height_shift (c.ratio_at h 0 0 e (by omega) i)
  have sw : c.diff h 0 = c.diff 0 h := by funext n; simp [diff, eq_comm]
  rw [Nat.add_comm h i, Nat.zero_add, sw] at l
  have div : ((c.distance h/2:ℕ):ℝ) = (c.distance h:ℝ)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (c.distance_even h)))
  rw [← div]
  exact l

end Cycle
end Collatz
