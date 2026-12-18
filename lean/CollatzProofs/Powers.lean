module

public import CollatzProofs.Rotation

/-! Elementary order computations for the two primes. -/

@[expose] public section
namespace Collatz

private lemma square_lift (n : ℕ) :
    ∃ u : ℕ, 3^(2^(n+1)) = 1 + 2^(n+3)*u ∧ u%2 = 1 := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨u, e, ho⟩ := ih
    refine ⟨u * (1 + 2^(n+2)*u), ?_, ?_⟩
    · rw [pow_succ 2 (n+1), pow_mul, e]
      ring
    · rw [Nat.mul_mod, ho, pow_succ' 2 (n+1), Nat.mul_assoc, Nat.add_mul_mod_self_left]

private lemma period_three (n : ℕ) : 3^(2^(n+1)) ≡ 1 [MOD 2^(n+3)] := by
  obtain ⟨u, e, _⟩ := square_lift n
  rw [e, add_comm 1]
  exact Nat.ModEq.modulus_mul_add

private lemma odd_excluded {x m a : ℕ} (hne : ¬ x ≡ 1 [MOD m])
    (hs : x^2 ≡ 1 [MOD m]) (ha : x^a ≡ 1 [MOD m]) : 2 ∣ a := by
  by_contra hn
  have e : a = 2 * (a/2) + 1 := by omega
  have h := (hs.pow (a/2)).mul_right x
  rw [e, pow_succ, pow_mul] at ha
  rw [one_pow, one_mul] at h
  exact hne (h.symm.trans ha)

theorem three_order (n a : ℕ) : 3^a ≡ 1 [MOD 2^(n+3)] ↔ 2^(n+1) ∣ a := by
  constructor
  · induction n generalizing a with
    | zero =>
      exact odd_excluded (by decide : ¬ 3 ≡ 1 [MOD 2^(0+3)]) (by decide)
    | succ n ih =>
      intro ha
      obtain ⟨b, rfl⟩ := ih a (ha.of_dvd (pow_dvd_pow _ (by omega)))
      rw [pow_mul] at ha
      have hne : ¬ 3^(2^(n+1)) ≡ 1 [MOD 2^(n+1+3)] := by
        obtain ⟨u, e, ho⟩ := square_lift n
        intro h
        rw [e, show n+1+3 = n+3+1 by omega, pow_succ 2 (n+3)] at h
        have h' : 2^(n+3)*u ≡ 2^(n+3)*0 [MOD 2^(n+3)*2] :=
          Nat.ModEq.add_left_cancel' 1 (by simpa only [mul_zero, add_zero] using h)
        have ho' : u%2 = 0%2 := Nat.ModEq.mul_left_cancel' (by positivity) h'
        omega
      have hs : (3^(2^(n+1)))^2 ≡ 1 [MOD 2^(n+1+3)] := by
        rw [← pow_mul, ← pow_succ]
        exact period_three (n+1)
      rw [pow_succ 2 (n+1)]
      exact Nat.mul_dvd_mul_left _ (odd_excluded hne hs ha)
  · rintro ⟨b, rfl⟩
    rw [pow_mul]
    simpa using (period_three n).pow b

private lemma multiplier_ordered {D : ℕ} (hd : D%2 = 1) (n : ℕ) {a b : ℕ} (hab : a ≤ b)
    (h : D*3^a ≡ D*3^b [MOD 2^(n+3)]) : a ≡ b [MOD 2^(n+1)] := by
  have hc : Nat.Coprime (2^(n+3)) D :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)).pow_left _
  have ht := Nat.ModEq.cancel_left_of_coprime hc h
  have h3 : Nat.Coprime (2^(n+3)) (3^a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply (Nat.modEq_iff_dvd' hab).mpr
  apply (three_order n _).mp
  apply Nat.ModEq.cancel_left_of_coprime h3
  rw [← pow_add, Nat.add_sub_of_le hab, mul_one]
  exact ht.symm

theorem multiplier_collision {D : ℕ} (hd : D%2 = 1) {n a b : ℕ}
    (h : D*3^a ≡ D*3^b [MOD 2^(n+3)]) : a ≡ b [MOD 2^(n+1)] := by
  rcases le_total a b with l | l
  · exact multiplier_ordered hd n l h
  · exact (multiplier_ordered hd n l h.symm).symm

private lemma cube_lift (n : ℕ) :
    ∃ u : ℕ, 2^(2*3^n) = 1 + 3^(n+1)*u ∧ u%3 = 1 := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨u, e, hm⟩ := ih
    refine ⟨u + 3 * (3^n * u^2 + (3^n)^2 * u^3), ?_, ?_⟩
    · rw [pow_succ 3 n, ← mul_assoc, pow_mul, e]; ring
    · rwa [Nat.add_mul_mod_self_left]

/-- Arbitrarily late powers of two solve any prescribed unit congruence
`2^f * b = -t (mod 3^s)`. -/
theorem target_power {b t : ℕ} (hb : b%3 ≠ 0) (ht : t%3 ≠ 0) (s N : ℕ) :
    ∃ f ≥ N, 3^s ∣ 2^f*b + t := by
  have unit (i : ℕ) : (2^i*b)%3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with d | d
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
    · exact hb (Nat.mod_eq_zero_of_dvd d)
  cases s with
  | zero => exact ⟨N, le_rfl, by simp⟩
  | succ s =>
    induction s with
    | zero =>
      have u := unit N
      by_cases h : 3 ∣ 2^N*b + t
      · exact ⟨N, le_rfl, h⟩
      · refine ⟨N+1, by omega, ?_⟩
        rw [pow_succ' 2 N, mul_assoc, pow_one, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h
        have e : (2^N*b)%3 = 1 ∨ (2^N*b)%3 = 2 := by omega
        have r : t%3 = 1 ∨ t%3 = 2 := by omega
        rcases e with a | a <;> rcases r with c | c <;> norm_num [a, c] at h
        all_goals norm_num [a, c]
    | succ s ih =>
      obtain ⟨f, hf, r, hr⟩ := ih
      obtain ⟨u, hu, u1⟩ := cube_lift s
      let d := 2*3^s
      let a := 2^f*b
      have ha : a+t = 3^(s+1)*r := hr
      have step (i v : ℕ) (e : 2^i*b + t = 3^(s+1)*v) :
          2^(i+d)*b + t = 3^(s+1)*(v + u*(2^i*b)) := by
        unfold d
        rw [pow_add, hu]
        linarith only [e]
      have e1 := step f r ha
      have e2 := step (f+d) _ e1
      have de : 2^(f+d)*b % 3 = a % 3 := by
        rw [pow_succ' 3 s, mul_assoc] at ha e1
        omega
      have m1 : u*(2^f*b) % 3 = a % 3 := by rw [Nat.mul_mod, u1, one_mul, Nat.mod_mod]
      have m2 : u*(2^(f+d)*b) % 3 = a % 3 := by
        rw [Nat.mul_mod, u1, one_mul, Nat.mod_mod, de]
      have h0 : a % 3 ≠ 0 := unit f
      have hd : 3 ∣ r ∨ 3 ∣ r + u*(2^f*b) ∨ 3 ∣ r + u*(2^f*b) + u*(2^(f+d)*b) := by
        have ra : r%3 = 0 ∨ r%3 = 1 ∨ r%3 = 2 := by omega
        have aa : a%3 = 1 ∨ a%3 = 2 := by omega
        rcases ra with h | h | h <;> rcases aa with k | k <;>
          norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, m1, m2, h, k]
      rcases hd with h | h | h
      · exact ⟨f, hf, by rw [hr, pow_succ 3 (s+1)]; exact Nat.mul_dvd_mul_left _ h⟩
      · exact ⟨f+d, by omega, by rw [e1, pow_succ 3 (s+1)]; exact Nat.mul_dvd_mul_left _ h⟩
      · exact ⟨f+d+d, by omega, by rw [e2, pow_succ 3 (s+1)]; exact Nat.mul_dvd_mul_left _ h⟩

end Collatz
