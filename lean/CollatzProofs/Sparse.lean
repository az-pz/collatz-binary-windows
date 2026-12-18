module

public import CollatzProofs.LogGap
public import CollatzProofs.Orbit
public import CollatzProofs.Powers

/-! Finite parts of the sparse-choice argument. No independence or
equidistribution of the parity bits is assumed or inferred here. -/

@[expose] public section
namespace Collatz
open Finset Real

def multiplier (D x i : ℕ) := D * 3^ones i x

lemma multiplier_odd {D : ℕ} (hd : D%2 = 1) (x i : ℕ) :
    multiplier D x i % 2 = 1 := by
  rw [multiplier, Nat.mul_mod, pow_three_odd, hd]

/-- For a switch between two block values, orient the switch from the
smaller to the larger value. Their difference is `d`. -/
theorem block_switch (x D i d : ℕ) :
    ones i (x + 2^i * (D*d)) = ones i x ∧
    run i (x + 2^i * (D*d)) = run i x + multiplier D x i * d := by
  constructor
  · exact ones_mod (by rw [Nat.add_comm]; exact Nat.ModEq.modulus_mul_add)
  · rw [run_lift, multiplier]; ring

lemma all_even (x n : ℕ) : ones n x = 0 ↔ x%2^n = 0 := by
  induction n generalizing x with
  | zero => simp [ones, Nat.mod_one]
  | succ n ih =>
    rw [ones, Nat.add_eq_zero_iff, ih, pow_succ']
    by_cases h : x%2 = 0
    · obtain ⟨t, he⟩ := Nat.dvd_of_mod_eq_zero h
      rw [he, step, ite_eq_left (by simp), Nat.mul_div_cancel_left _ (by decide)]
      simp only [Nat.dvd_iff_mod_eq_zero.symm, Nat.dvd_mul_right, true_and]
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).symm
    · have hn : ¬ 2 * 2^n ∣ x := fun a => h (Nat.mod_eq_zero_of_dvd
        (dvd_trans (dvd_mul_right _ _) a))
      exact ⟨fun e => (h e.1).elim, fun e => (hn (Nat.dvd_of_mod_eq_zero e)).elim⟩

theorem switch_active {D d L : ℕ} (hd : D%2 = 1) (hp : 0 < d) (hlt : d < 2^L) (x i : ℕ) :
    0 < ones L (run i x) ∨ 0 < ones L (run i (x + 2^i * (D*d))) := by
  by_contra! hn
  obtain ⟨l, r⟩ := hn
  rw [(block_switch x D i d).2] at r
  have hl := (all_even _ _).mp (Nat.eq_zero_of_le_zero l)
  have hr := (all_even _ _).mp (Nat.eq_zero_of_le_zero r)
  rw [Nat.add_mod, hl, zero_add, Nat.mod_mod] at hr
  have hm : Nat.Coprime (2^L) (multiplier D x i) :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (multiplier_odd hd x i))).pow_left _
  exact hlt.not_ge (Nat.le_of_dvd hp (hm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hr)))

private lemma recover {a b m : ℕ} (r : a%m = b%m) (q : a/m = b/m) : a = b := by
  have h := Nat.mod_add_div a m
  rw [r, q, Nat.mod_add_div] at h
  exact h.symm

/-- Even for an even switch size, the output difference loses at most
`L` bits about the multiplier: in fact there are at most `d` possibilities. -/
theorem switch_fiber {d m z : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ a ∈ s, a < m ∧ a*d % m = z) : s.card ≤ d := by
  rw [← card_range d]
  apply card_le_card_of_injOn (fun a => a*d / m)
  · intro a ha
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (hs a ha).1 hd))
  · intro a ha b hb h
    exact Nat.mul_right_cancel hd (recover ((hs a ha).2.trans (hs b hb).2.symm) h)

private lemma count_strict {i j L x : ℕ} (h : i < j) (act : 0 < ones L (run (i*L) x)) :
    ones (i*L) x < ones (j*L) x := by
  have le : i*L+L ≤ j*L := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right L h
  obtain ⟨t, e⟩ := Nat.exists_eq_add_of_le le
  rw [e, ones_add, ones_add (i*L)]
  omega

/-- Among active block starts a fixed multiplier has at most one occurrence
per quotient of the odd count by the order of 3. Here `q = n + 3`. -/
theorem multiplier_fiber {D : ℕ} (hd : D%2 = 1) (x B L n z : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < B ∧ 0 < ones L (run (i*L) x) ∧
        multiplier D x (i*L) % 2^(n+3) = z) :
    s.card ≤ B*L / 2^(n+1) + 1 := by
  rw [← card_range (B*L / 2^(n+1) + 1)]
  apply card_le_card_of_injOn (fun i => ones (i*L) x / 2^(n+1))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      ((ones_le _ _).trans (Nat.mul_le_mul_right L (hs i hi).1.le))))
  · intro i hi j hj h
    have a := hs i hi
    have b := hs j hj
    have eq : ones (i*L) x = ones (j*L) x := recover
      (multiplier_collision hd (n := n) (a.2.2.trans b.2.2.symm)) h
    rcases lt_trichotomy i j with l | l | l
    · exact ((count_strict l a.2.1).ne eq).elim
    · exact l
    · exact ((count_strict l b.2.1).ne eq.symm).elim

/-- The last telescoping step in the multiscale argument, for any normalized
record entropy `h`. Obtaining the one-step losses from a bias is separate. -/
theorem finite_scale_loss (h : ℕ → ℝ) (a r n : ℕ) (δ : ℝ)
    (start : h a ≤ 2) (last : 0 ≤ h (r^n*a))
    (loss : ∀ i < n, h (r^(i+1)*a) ≤ h (r^i*a) - δ/2) : n*δ ≤ 4 := by
  have e (j : ℕ) (hj : j ≤ n) : h (r^j*a) ≤ 2 - j*δ/2 := by
    induction j with
    | zero => simpa using start
    | succ j ih => rw [Nat.cast_succ]; linarith [ih (by omega), loss j hj]
  linarith [e n le_rfl]

/-- A concrete count threshold implies the descent in the draft. This
does not assert how often the threshold is met. -/
theorem sparse_descent {m x : ℕ} (hm : 400 ≤ m) (lo : 2^m ≤ x) (hi : x < 2^(m+1))
    (bias : 500 * ones m x ≤ 251*m) : (run m x : ℝ) < (x:ℝ) ^ (4/5:ℝ) := by
  have ex : run m x < 3^(ones m x + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^m)
    refine (run_bound m x).trans_le ?_
    rw [pow_succ' 2 m] at hi
    rw [pow_succ 3]
    nlinarith [Nat.mul_le_mul_left (3^ones m x) (show x + 2^m ≤ 3 * 2^m by omega)]
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) lo
  have hl : (2:ℝ)^m ≤ x := by exact_mod_cast lo
  have e := (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mpr hl
  rw [logb_pow, log_two_self, mul_one] at e
  have b : 500 * (ones m x:ℝ) ≤ 251*(m:ℝ) := by exact_mod_cast bias
  have hm' : (400:ℝ) ≤ m := by exact_mod_cast hm
  apply lt_trans (show (run m x:ℝ) < 3^(ones m x + 1) by exact_mod_cast ex)
  apply (logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [logb_pow, Nat.cast_succ, logb_rpow_eq_mul_logb_of_pos (by positivity)]
  have l := mul_lt_mul_of_pos_left alpha_bounds.2 (show 0 < (ones m x:ℝ)+1 by positivity)
  unfold alpha at l
  linarith

end Collatz
