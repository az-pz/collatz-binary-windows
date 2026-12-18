module

public import CollatzProofs.Rotation

/-! Selecting a leading word. Normalizing powers of 3 into [1,2) and
pigeonholing gives a sufficiently fine multiplicative step, on either side
of 1. This avoids assuming an irrational-rotation theorem. -/

@[expose] public section
namespace Collatz

private lemma fine_step {L U : ℝ} (hL : 0 < L) (h : L < U) :
    ∃ p q : ℕ, let r := (2:ℝ)^q / 3^p
               r ≠ 1 ∧ L*r < U ∧ L < U*r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (L / (U-L))
  have hn : 0 < (N:ℝ) := lt_trans (div_pos hL (sub_pos.mpr h)) hN
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hN
  let k (i : ℕ) := Nat.log 2 (3^i)
  let m (i : ℕ) := (3:ℝ)^i / 2^k i
  have band (i : ℕ) : 1 ≤ m i ∧ m i < 2 := by
    unfold m
    rw [one_le_div (by positivity), div_lt_iff₀ (by positivity)]
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^i)
    rw [pow_succ'] at hi
    constructor
    · exact_mod_cast Nat.pow_log_le_self 2 (by positivity : 3^i ≠ (0:ℕ))
    · exact_mod_cast hi
  let color (i : ℕ) : Fin (N*2) := ⟨⌊(N:ℝ)*m i⌋₊, by
    have hm := (band i).1
    rw [Nat.floor_lt (by nlinarith)]
    push_cast
    exact mul_lt_mul_of_pos_left (band i).2 hn⟩
  have close (i j : ℕ) (he : color i = color j) : L*m i < U*m j := by
    have e : ⌊(N:ℝ)*m i⌋₊ = ⌊(N:ℝ)*m j⌋₊ := congrArg Fin.val he
    have mj : 0 < m j := by linarith [(band j).1]
    have hi := Nat.lt_floor_add_one ((N:ℝ)*m i)
    rw [e] at hi
    have lt := hi.trans_le (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)*m j)) 1)
    apply (mul_lt_mul_iff_right₀ hn).mp
    linarith only [mul_lt_mul_of_pos_left lt hL, mul_lt_mul_of_pos_right hN mj,
      le_mul_of_one_le_right hL.le (band j).1]
  obtain ⟨i, j, lt, he⟩ : ∃ i j, j < i ∧ color i = color j := by
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite color
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨j, i, l, e.symm⟩
    · exact ⟨i, j, l, e⟩
  let p := i-j
  let q := k i - k j
  have hp : 0 < p := Nat.sub_pos_of_lt lt
  have kp : k j ≤ k i := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) lt.le)
  let r := (2:ℝ)^q / 3^p
  have e : r * m i = m j := by
    have e3 : (3:ℝ)^i = 3^p * 3^j := by rw [← pow_add, Nat.sub_add_cancel lt.le]
    have e2 : (2:ℝ)^k i = 2^q * 2^k j := by rw [← pow_add, Nat.sub_add_cancel kp]
    unfold r m
    rw [e3, e2]
    field_simp
  have mi : 0 < m i := by linarith [(band i).1]
  refine ⟨p, q, ?_, ?_, ?_⟩
  · apply div_ne_one_of_ne
    intro bad
    have ee : (2:ℕ)^q = 3^p := by exact_mod_cast bad
    have hd : 3 ∣ (2:ℕ)^q := by rw [ee]; exact dvd_pow_self 3 hp.ne'
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  · apply (mul_lt_mul_iff_left₀ mi).mp
    rw [mul_assoc, e]
    exact close j i he.symm
  · apply (mul_lt_mul_iff_left₀ mi).mp
    rw [mul_assoc, e]
    exact close i j he

private lemma reach_scale {L U r : ℝ} (hL : 0 < L) (h : L < U) (hr : 0 < r)
    (ne : r ≠ 1) (a : L*r < U) (b : L < U*r) (N : ℕ) :
    ∃ n ≥ N, ∃ m k : ℕ, L*3^n < 2^m*r^k ∧ 2^m*r^k < U*3^n := by
  have hU := hL.trans h
  rcases lt_or_gt_of_ne ne with l | l
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (U*3^N) (by norm_num : (1:ℝ)<2)
    obtain ⟨k, lo, hi⟩ := exists_nat_pow_near_of_lt_one
      (by positivity : 0 < U*3^N/2^m) ((div_le_one (by positivity)).mpr hm.le) hr l
    rw [lt_div_iff₀ (by positivity)] at lo
    rw [div_le_iff₀ (by positivity)] at hi
    refine ⟨N, le_rfl, m, k+1, ?_, by linarith⟩
    rw [pow_succ]
    linarith only [mul_lt_mul_of_pos_right b (by positivity : 0 < (3:ℝ)^N),
      mul_le_mul_of_nonneg_right hi hr.le]
  · obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1/L) (by norm_num : (1:ℝ)<3)
    let n := max N s
    have h3 : 1 ≤ L*3^n := by
      have g : 1/L < (3:ℝ)^n :=
        hs.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
      rw [div_lt_iff₀ hL] at g
      linarith
    obtain ⟨k, lo, hi⟩ := exists_nat_pow_near h3 l
    refine ⟨n, le_max_left _ _, 0, k+1, by simpa using hi, ?_⟩
    rw [pow_zero, one_mul, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right lo hr.le,
      mul_lt_mul_of_pos_right a (by positivity : 0 < (3:ℝ)^n)]

theorem scale_interval {L U : ℝ} (hL : 0 < L) (h : L < U) (N : ℕ) :
    ∃ n ≥ N, ∃ m : ℕ, L*3^n < 2^m ∧ 2^m < U*3^n := by
  obtain ⟨p, q, ne, a, b⟩ := fine_step hL h
  obtain ⟨n, hn, m, k, lo, hi⟩ := reach_scale hL h (by positivity) ne a b N
  refine ⟨n + p*k, by omega, m + q*k, ?_⟩
  rw [div_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at lo
  rw [div_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hi
  rw [pow_add, pow_add]
  constructor <;> linarith

theorem leading_scales {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (s : ℕ) :
    ∃ j l : ℕ, 0 < j ∧ p * 3^(s+j) < 2^l*b ∧ 2^l*b < (p+1)*3^(s+j) := by
  have bp : 0 < (b:ℝ) := by positivity
  obtain ⟨n, hn, l, lo, hi⟩ := scale_interval (by positivity : 0 < (p:ℝ)/b)
    (show (p:ℝ)/b < (p+1)/b from div_lt_div_of_pos_right (by linarith) bp) (s+1)
  obtain ⟨j, he⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  refine ⟨j, l, by omega, ?_⟩
  rw [he, div_mul_eq_mul_div, div_lt_iff₀ bp] at lo
  rw [he, div_mul_eq_mul_div, lt_div_iff₀ bp] at hi
  exact_mod_cast And.intro lo hi

end Collatz
