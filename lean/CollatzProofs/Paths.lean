module

public import CollatzProofs.Targets

/-! Paths on which *each* vertex, not only the starting integer, reaches
1 within twice its binary length. -/

@[expose] public section
namespace Collatz

def width (x : ℕ) := Nat.log 2 x + 1

def Fast (x : ℕ) : Prop := ∃ n ≤ 2 * width x, run n x = 1

def Good (B x : ℕ) : Prop := B < x ∧ Fast x

def Eligible (B K x y : ℕ) : Prop :=
  ∃ t ≥ K, run t x = y ∧ ∀ i ≤ t, Good B (run i x)

lemma below_width (x : ℕ) : x < 2^width x := Nat.lt_pow_succ_log_self (by decide) _

lemma good_from_power {B x t f b n : ℕ} (hb : 0 < b) (hh : run t x = 2^f*b)
    (hit : run n b = 1) (big : 3*t+n+B ≤ f) : Good B x := by
  have g : 2^f ≤ 2^t*x := calc
    _ ≤ 2^f*b := Nat.le_mul_of_pos_right _ hb
    _ = run t x := hh.symm
    _ ≤ _ := run_growth _ _
  have cap : 2^B ≤ x := by
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+B ≤ f by omega)
    rw [pow_add] at z
    exact Nat.le_of_mul_le_mul_left (z.trans g) (by positivity)
  have len : f < t + width x := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact g.trans_lt (Nat.mul_lt_mul_of_pos_left (below_width _) (by positivity))
  exact ⟨Nat.lt_two_pow_self.trans_le cap, t+f+n, by omega,
    by rw [run_add, run_add t f, hh, run_halves, hit]⟩

lemma prefix_good {B x t f b n : ℕ} (hb : 0 < b) (hh : run t x = 2^f*b)
    (hit : run n b = 1) (big : 3*t+n+B ≤ f) (i : ℕ) (hi : i ≤ t) : Good B (run i x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [run_add] at hh
  exact good_from_power hb hh hit (by omega)

lemma Good.scaled {B b : ℕ} (hb : Good B b) (n : ℕ) : Good B (2^n*b) := by
  obtain ⟨lt, t, ht, e⟩ := hb
  have bp : 0 < b := by omega
  have l : n + Nat.log 2 b ≤ Nat.log 2 (2^n*b) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 bp.ne')
  refine ⟨lt.trans_le (Nat.le_mul_of_pos_left b (by positivity)), n+t, ?_, ?_⟩
  · unfold width at *; omega
  · rw [run_add, run_halves, e]

lemma run_partial_halves {j f : ℕ} (h : j ≤ f) (b : ℕ) :
    run j (2^f*b) = 2^(f-j)*b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, run_halves]

theorem family_paths (F : Finset Block) {p B b : ℕ} (hp : 0 < p) (unit : b%3 ≠ 0)
    (good : Good B b) (K : ℕ) : ∃ u, Begins p u ∧ ∀ w ∈ F, Eligible B K (w.put u) b := by
  obtain ⟨C, h⟩ := family_targets F hp unit
  obtain ⟨n, _, done⟩ := good.2
  obtain ⟨u, f, hf, hu, all⟩ := h (3*C+n+B+K)
  refine ⟨u, hu, fun w hw => ?_⟩
  obtain ⟨t, ht, hit⟩ := all w hw
  refine ⟨t+f, by omega, by rw [run_add, hit, run_halves], ?_⟩
  intro i hi
  rcases le_total i t with le | le
  · exact prefix_good (by omega) hit done (by omega) i le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [run_add, hit, run_partial_halves (by omega)]
    exact good.scaled _

lemma large_factor (C N : ℕ) : ∃ k ≥ N, C*2^k < 3^k := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C:ℝ) (by norm_num : (1:ℝ) < 3/2)
  let k := max N j
  have h : (C:ℝ) < (3/2:ℝ)^k :=
    hj.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  rw [div_pow, lt_div_iff₀ (by positivity)] at h
  exact ⟨k, le_max_left _ _, by exact_mod_cast h⟩

private lemma room {x b k f K : ℕ}
    (g : 2^(2*K)*(b+1)*2^k < 3^k) (e : 3^k*(x+1) = 2^k*(2^f*b+1)) :
    2^(2*K)*x < 2^f := by
  apply Nat.lt_of_mul_lt_mul_right (a := 3^k)
  calc
    _ ≤ 2^(2*K)*(3^k*(x+1)) := by
      rw [show 2^(2*K)*x*3^k = 2^(2*K)*(3^k*x) by ring]
      gcongr; omega
    _ = 2^(2*K)*(2^k*(2^f*b+1)) := by rw [e]
    _ ≤ 2^(2*K)*(2^k*(2^f*b+2^f)) := by
      gcongr; exact Nat.one_le_pow _ _ (by decide)
    _ = 2^f*(2^(2*K)*(b+1)*2^k) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left g (by positivity)

/-- The last K steps after the rise are halvings. This gives a common
leading word even for an adaptively chosen overshoot into the end window. -/
theorem rising_path {p : ℕ} (hp : 0 < p) (B K : ℕ) :
    ∃ x y, x%3 ≠ 0 ∧ Eligible B K x y ∧
      ∀ i < K, ∀ j < K, ∃ w : Block, run j y = w.put p ∧ run i x < 2^w.len := by
  obtain ⟨b, pre, unit, n, done⟩ := unit_extension hp
  have bp := hp.trans_le pre.le
  obtain ⟨v, rfl⟩ := pre
  let b := v.put p
  obtain ⟨k, hk, g⟩ := large_factor (2^(2*K)*(b+1)) K
  obtain ⟨f, hf, d, eq⟩ := target_power unit (by decide : 1%3 ≠ 0) (k+1) (3*k+n+B+K)
  let y := 2^f*b
  let x := 2^k*(3*d)-1
  have hd : 0 < d := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, mul_zero] at eq
    omega
  have ex : x+1 = 2^k*(3*d) := Nat.sub_add_cancel (show 0 < 2^k*(3*d) by positivity)
  have e : 3^k*(x+1) = 2^k*(2^f*b+1) := by
    rw [ex, show 2^f*b+1 = 3^(k+1)*d from eq, pow_succ]
    ring
  have hit := reverse_rise e
  have xu : x%3 ≠ 0 := by
    have h : 3 ∣ x+1 := by rw [ex]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    omega
  refine ⟨x, y, xu, ⟨k, hk, hit, prefix_good bp hit done (by omega)⟩, ?_⟩
  intro i hi j hj
  let tail : Block := ⟨f-j, 0, by positivity⟩
  refine ⟨v.cat tail, ?_, ?_⟩
  · rw [Block.cat_put]
    simpa only [y, b, tail, Block.put, zero_add] using run_partial_halves (show j ≤ f by omega) b
  · have hs : 2^j*run i x < 2^f := calc
      _ ≤ 2^j*(2^i*x) := Nat.mul_le_mul_left _ (run_growth _ _)
      _ = 2^(j+i)*x := by rw [pow_add, mul_assoc]
      _ ≤ 2^(2*K)*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ < _ := room g e
    have h : run i x < 2^(f-j) := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^j)
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
      exact hs
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (f-j) v.len))

end Collatz
