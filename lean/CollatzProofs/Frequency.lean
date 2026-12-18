module

public import CollatzProofs.Scoring

/-! The two sparse-block conclusions: simultaneous joint-window frequencies
and a descent after exactly `B*L` shortcuts for all but exponentially few
choices. The exponent counts independent choices, not input digits. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real
variable {B L k : ℕ}

def frequency (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ((range n).filter P).card / (n:ℝ)

def discrepancy (s : Source B L) (z : Choices B) (k u v : ℕ) : ℝ :=
  frequency (B*L) (fun i => s.input z / 2^i % 2^k = u ∧ run i (s.start z) % 2^k = v) -
    1/(2:ℝ)^k * frequency (B*L) (fun i => s.input z / 2^i % 2^k = u)

private def indicatorTest (u v : Fin (2^k)) : Test k where
  value w := (if w.1 = u.val ∧ w.2 = v.val then 1 else 0) -
    1/(2:ℝ)^k * (if w.1 = u.val then 1 else 0)
  bound w := by
    have h : 1/(2:ℝ)^k ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have h' : 0 ≤ 1/(2:ℝ)^k := by positivity
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  center x := by
    by_cases hu : x = u.val
    · simp only [hu, true_and, ↓reduceIte, mul_one, sum_sub_distrib, sum_ite_eq',
        mem_range, v.isLt, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_cancel₀ _ (by positivity), sub_self]
    · simp [hu]

private def negate (T : Test k) : Test k where
  value w := -T.value w
  bound w := by rw [abs_neg]; exact T.bound w
  center u := by rw [sum_neg_distrib, T.center, neg_zero]

private lemma indicator_sum (s : Source B L) (z : Choices B) (hb : 0 < B) (hl : 0 < L)
    (u v : Fin (2^k)) :
    (∑ i ∈ range (B*L), (indicatorTest (k := k) u v).score (s.pair z) i) =
      discrepancy s z k u v * B * L := by
  simp only [Test.score, indicatorTest, cell, advance, cut, Source.pair, discrepancy, frequency,
    sum_sub_distrib, ← mul_sum, sum_boole, Nat.cast_mul]
  field_simp

private abbrev Index (k : ℕ) := Fin (2^k) × Fin (2^k) × Bool

private def testAt (k : ℕ) (i : Index k) : Test k :=
  if i.2.2 then indicatorTest i.1 i.2.1 else negate (indicatorTest i.1 i.2.1)

private lemma absorb (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ B ≥ N, (Fintype.card (Index k):ℝ) * (2:ℝ)^((1-η)*B) ≤
      (2:ℝ)^((1-η/2)*B) := by
  obtain ⟨N, hn⟩ := exists_nat_ge (2*(k+k+1:ℝ)/η)
  refine ⟨N, fun B hb => ?_⟩
  have ht := (div_le_iff₀ he).mp (hn.trans (Nat.cast_le.mpr hb))
  have card : (Fintype.card (Index k):ℝ) = (2:ℝ)^((k:ℝ)+k+1) := by
    simp [Index, rpow_add (by norm_num : (0:ℝ)<2), mul_assoc]
  rw [card, ← rpow_add (by norm_num : (0:ℝ)<2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A single small exceptional set suffices for *all* input/output pairs.
The error is absolute, including for input words of zero frequency. -/
theorem joint_frequency (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∃ N : ℕ, ∀ B ≥ N, ∀ L : ℕ, 0 < L →
      (L:ℝ) ≤ c * logb 2 B → ∀ s : Source B L, ∃ bad : Finset (Choices B),
      (bad.card:ℝ) ≤ (2:ℝ)^((1-η)*B) ∧
      ∀ z ∉ bad, ∀ u < 2^k, ∀ v < 2^k, |discrepancy s z k u v| ≤ ε := by
  classical
  obtain ⟨c, cp, η, ep, N, tail⟩ := exponential_tail hk he
  obtain ⟨M, cost⟩ := absorb k ep
  refine ⟨c, cp, η/2, by positivity, max N M + 1, ?_⟩
  intro B hB L hl fit s
  have hb : 0 < B := by omega
  let E (i : Index k) : Finset (Choices B) :=
    univ.filter (fun z => ε*B*L ≤ ∑ t ∈ range (B*L), (testAt k i).score (s.pair z) t)
  refine ⟨univ.biUnion E, ?_, ?_⟩
  · have cap (i : Index k) (_ : i ∈ univ) : ((E i).card:ℝ) ≤ (2:ℝ)^((1-η)*B) :=
      tail B (by omega) L hl fit s (testAt k i) (E i) (fun _ h => (mem_filter.mp h).2)
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := univ) (t := E))
    rw [Nat.cast_sum] at h
    have b := h.trans (sum_le_sum cap)
    rw [sum_const, card_univ, nsmul_eq_mul] at b
    exact b.trans (cost B (by omega))
  · intro z hz u hu v hv
    let a : Fin (2^k) := ⟨u, hu⟩
    let b : Fin (2^k) := ⟨v, hv⟩
    have h := indicator_sum s z hb hl a b
    by_contra! bad
    apply hz
    rcases lt_abs.mp bad with pos | neg
    · refine mem_biUnion.mpr ⟨(a,b,true), mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      change ε*B*L ≤ ∑ t ∈ range (B*L), (indicatorTest a b).score (s.pair z) t
      rw [h]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pos.le
        (Nat.cast_nonneg B)) (Nat.cast_nonneg L)
    · refine mem_biUnion.mpr ⟨(a,b,false), mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      change ε*B*L ≤ ∑ t ∈ range (B*L), -(indicatorTest a b).score (s.pair z) t
      rw [sum_neg_distrib, h, ← neg_mul, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right neg.le
        (Nat.cast_nonneg B)) (Nat.cast_nonneg L)

private def parityTest : Test 1 where
  value w := if w.2 = 1 then 1 else -1
  bound w := by split <;> norm_num
  center u := by norm_num [sum_range_succ]

private lemma parity_sum (s : Source B L) (z : Choices B) (n : ℕ) :
    ∑ i ∈ range n, parityTest.score (s.pair z) i = 2*(ones n (s.start z):ℝ) - n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [sum_range_succ, ih, ones_snoc, Nat.cast_add, Nat.cast_succ]
    rcases Nat.mod_two_eq_zero_or_one (run n (s.start z)) with h | h <;>
      simp [parityTest, Test.score, cell, advance, cut, Source.pair, h] <;> ring

/-- Use `A = 2^(B*L)` to prepend the leading 1 and `D = 1` for unscaled
input digits. The integer `x` in the conclusion is the full starting value. -/
theorem sparse_block_descent :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∃ N : ℕ, ∀ B ≥ N, ∀ L : ℕ, 0 < L →
      (L:ℝ) ≤ c * logb 2 B → ∀ s : Source B L, s.A = 2^(B*L) → s.D = 1 →
      ∃ bad : Finset (Choices B), (bad.card:ℝ) ≤ (2:ℝ)^((1-η)*B) ∧
        ∀ z ∉ bad, let x := s.start z
                   (run (B*L) x : ℝ) < (x:ℝ)^(4/5:ℝ) := by
  classical
  obtain ⟨c, cp, η, ep, N, tail⟩ :=
    exponential_tail (by decide : 0 < 1) (by norm_num : (0:ℝ) < 1/250)
  refine ⟨c, cp, η, ep, max N 400, ?_⟩
  intro B hB L hl fit s hA hD
  let bad := univ.filter (fun z => 251*(B*L) < 500*ones (B*L) (s.start z))
  refine ⟨bad, tail B (by omega) L hl fit s parityTest bad ?_, ?_⟩
  · intro z hz
    have h : 251*((B*L:ℕ):ℝ) < 500*(ones (B*L) (s.start z):ℝ) := by
      exact_mod_cast (mem_filter.mp hz).2
    rw [parity_sum, Nat.cast_mul]
    rw [Nat.cast_mul] at h
    linarith
  · intro z hz
    have size := s.input_lt z
    have eq : s.start z = 2^(B*L) + s.input z := by simp [Source.start, hA, hD]
    have low : 400 ≤ B*L := (max_le_iff.mp hB).2.trans (Nat.le_mul_of_pos_right B hl)
    refine sparse_descent low (by omega) (by rw [pow_succ]; omega) ?_
    exact le_of_not_gt fun e => hz (mem_filter.mpr ⟨mem_univ _, e⟩)

end Collatz.Digits
