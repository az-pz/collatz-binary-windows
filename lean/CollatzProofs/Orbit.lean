module

public import CollatzProofs.Rotation

/-! Arithmetic of finite shortcut trajectories. All bits are read low first
in `parities`; `run n x` takes `n` steps starting at `x`, even past 1. -/

@[expose] public section
namespace Collatz

def run (n x : ℕ) := (step 1)^[n] x

@[simp] lemma run_zero (x : ℕ) : run 0 x = x := rfl

@[simp] lemma run_one (x : ℕ) : run 1 x = step 1 x := rfl

lemma run_add (n m x : ℕ) : run (n+m) x = run m (run n x) := by
  rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _

lemma run_first (n x : ℕ) : run (n+1) x = run n (step 1 x) :=
  Function.iterate_succ_apply _ _ _

lemma run_last (n x : ℕ) : run (n+1) x = step 1 (run n x) :=
  Function.iterate_succ_apply' _ _ _

lemma run_halves (t x : ℕ) : run t (2^t * x) = x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_first, pow_succ', mul_assoc]
    simp [step, ih]

lemma run_rise (t x : ℕ) (hx : 0 < x) : run t (2^t * x - 1) = 3^t * x - 1 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have h : 0 < 2^t * x := by positivity
    have eq : step 1 (2 * (2^t * x) - 1) = 2^t * (3*x) - 1 := by
      rw [show 2^t * (3*x) = 3 * (2^t*x) by ring]
      unfold step; split <;> omega
    rw [run_first, pow_succ', mul_assoc, eq, ih _ (by positivity), pow_succ, mul_assoc]

lemma step_growth (x : ℕ) : step 1 x ≤ 2*x := by unfold step; split <;> omega

lemma run_growth (n x : ℕ) : run n x ≤ 2^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_last, pow_succ', mul_assoc]
    exact (step_growth _).trans (Nat.mul_le_mul_left 2 ih)

def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%2 + ones n (step 1 x)

lemma ones_snoc (n x : ℕ) : ones (n+1) x = ones n x + run n x % 2 := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    change x%2 + ones (n+1) (step 1 x) = (x%2 + ones n (step 1 x)) + run (n+1) x % 2
    rw [ih, run_first, Nat.add_assoc]

lemma ones_add (n m x : ℕ) : ones (n+m) x = ones n x + ones m (run n x) := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    rw [← Nat.add_assoc, ones_snoc, ih, run_add, ones_snoc m, Nat.add_assoc]

lemma ones_le (n x : ℕ) : ones n x ≤ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih => rw [ones_snoc]; omega

lemma pow_three_odd (n : ℕ) : 3^n % 2 = 1 := by
  rw [Nat.pow_mod]; simp

lemma step_lift (x t : ℕ) :
    step 1 (x + 2*t) = step 1 x + 3^(x%2) * t := by
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;>
    simp [step, Nat.add_mul_mod_self_left, e] <;> omega

theorem run_lift (n x t : ℕ) :
    run n (x + 2^n*t) = run n x + 3^ones n x * t := by
  induction n generalizing x t with
  | zero => simp [ones]
  | succ n ih =>
    rw [run_first, run_first n x, pow_succ', mul_assoc, step_lift, ones, pow_add,
      show 3^(x%2) * (2^n*t) = 2^n * (3^(x%2)*t) by ring, ih]
    ring

lemma parities_mod {x y n : ℕ} :
    (∀ i < n, run i x % 2 = run i y % 2) ↔ x ≡ y [MOD 2^n] := by
  induction n generalizing x y with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    rw [pow_succ']
    constructor
    · intro e
      have ep : x % 2 = y % 2 := e 0 (by omega)
      have hs := ((ih (x := step 1 x) (y := step 1 y)).mp (by
        intro i hi; simpa only [run_first] using e (i+1) (by omega))).mul_left' 2
      rw [twice_step (by decide : 1%2=1), twice_step (by decide : 1%2=1), ep] at hs
      have hc : Nat.Coprime (2*2^n) (3^(y%2)) := by
        rw [← pow_succ']
        exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
      exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ hs)
    · intro h i hi
      have ep : x%2 = y%2 := h.of_dvd (dvd_mul_right _ _)
      cases i with
      | zero => exact ep
      | succ i =>
        rw [run_first, run_first]
        apply (ih.mpr _) i (by omega)
        apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
        rw [twice_step (by decide : 1%2=1), twice_step (by decide : 1%2=1), ep]
        exact (h.mul_left _).add_right _

lemma ones_mod {x y n : ℕ} (h : x ≡ y [MOD 2^n]) : ones n x = ones n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones_snoc, ones_snoc, ih (h.of_dvd (pow_dvd_pow 2 (by omega))),
      parities_mod.mpr h n (by omega)]

def parities (n : ℕ) (x : Fin (2^n)) (i : Fin n) : Fin 2 :=
  ⟨run i.val x.val % 2, Nat.mod_lt _ (by decide)⟩

theorem parities_bijective (n : ℕ) : Function.Bijective (parities n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y h
  have he : x.val ≡ y.val [MOD 2^n] := parities_mod.mp fun i hi =>
    congrArg Fin.val (congrFun h ⟨i, hi⟩)
  exact Fin.ext (he.eq_of_lt_of_lt x.isLt y.isLt)

theorem flip_next (n x : ℕ) : run n (x + 2^n) % 2 ≠ run n x % 2 := by
  have e := run_lift n x 1
  simp only [mul_one] at e
  rw [e, Nat.add_mod, pow_three_odd]
  omega

/-- The scaled error is strictly below `3^ones * 2^n`. -/
theorem run_bound (n x : ℕ) : 2^n * run n x < 3^ones n x * (x + 2^n) := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    rw [run_first, ones, pow_succ', pow_add]
    calc
      _ < 2 * (3^ones n (step 1 x) * (step 1 x + 2^n)) := by
        rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (ih _) (by decide)
      _ = 3^ones n (step 1 x) * (2*step 1 x + 2*2^n) := by ring
      _ ≤ 3^ones n (step 1 x) * (3^(x%2) * (x + 2 * 2^n)) := by
        apply Nat.mul_le_mul_left
        rcases Nat.mod_two_eq_zero_or_one x with e | e <;>
          rw [twice_step (by decide : 1%2=1), e] <;>
          norm_num
        have : 0 < 2^n := by positivity
        omega
      _ = _ := by ring

end Collatz
