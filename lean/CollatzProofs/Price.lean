module

public import CollatzProofs.Switch

/-! A normalized weight on multipliers can charge only a small average
log price. Active blocks are counted deterministically, inactive blocks
are paid for by the local involution. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real

structure Price (q : ℕ) where
  weight : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ weight m
  total : ∑ m ∈ range (2^q), weight m ≤ (2:ℝ)^q

namespace Price
variable {q B L : ℕ} (P : Price q)

def fee (m : ℕ) := log (1 + P.weight m)

lemma fee_nonneg (m : ℕ) : 0 ≤ P.fee m :=
  log_nonneg (le_add_of_nonneg_right (P.nonneg m))

lemma fee_upper {m : ℕ} (hm : m < 2^q) (hq : 0 < q) : P.fee m ≤ 2*q := by
  have w := P.nonneg m
  have cost := (single_le_sum (f := P.weight) (fun i _ => P.nonneg i)
    (mem_range.mpr hm)).trans P.total
  have one : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have le := log_le_log (show 0 < 1+P.weight m by positivity)
    (show 1+P.weight m ≤ 2*2^q by linarith)
  rw [log_mul (by norm_num) (by positivity), log_pow] at le
  have ge : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold fee
  nlinarith [log2_bounds.2]

open scoped Classical in
def activeFee (s : Source B L) (z : Choices B) (j : ℕ) :=
  if s.Active z j then P.fee (s.mult q z j) else 0

lemma active_bounds (s : Source B L) (z : Choices B) (j : ℕ) (hq : 0 < q) :
    0 ≤ P.activeFee s z j ∧ P.activeFee s z j ≤ 2*q := by
  unfold activeFee
  split
  · exact ⟨P.fee_nonneg _, P.fee_upper (Nat.mod_lt _ (by positivity)) hq⟩
  · constructor <;> positivity

private lemma active_sum (s : Source B L) (z : Choices B) (hl : 0 < L)
    (hq : 3 ≤ q) (fit : 2^q ≤ B) :
    ∑ j ∈ range B, P.activeFee s z j ≤ 5*L*B := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hq
  rw [add_comm] at hn
  subst q
  let I := (range B).filter (s.Active z)
  let M := s.mult (n+3) z
  let r := B*L / 2^(n+1) + 1
  have count (y : ℕ) : (I.filter fun i => M i = y).card ≤ r := by
    apply multiplier_fiber s.odd (s.start z) B L n y
    intro i hi
    obtain ⟨h, e⟩ := mem_filter.mp hi
    obtain ⟨l, a⟩ := mem_filter.mp h
    exact ⟨mem_range.mp l, a, e⟩
  have multi := weighted_fibers I (2^(n+3)) r M P.weight P.nonneg
    (fun i _ => Nat.mod_lt _ (by positivity)) count
  have bound : (r:ℝ)*2^(n+3) ≤ 5*L*B := by
    have h : (↑(B*L/2^(n+1):ℕ):ℝ)*2^(n+1) ≤ B*L := by
      exact_mod_cast Nat.div_mul_le_self (B*L) (2^(n+1))
    have p : (2:ℝ)^(n+3) ≤ B := by exact_mod_cast fit
    have b : (B:ℝ) ≤ L*B := by exact_mod_cast Nat.le_mul_of_pos_left B hl
    unfold r
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [show (2:ℝ)^(n+3) = 4*2^(n+1) by ring] at p ⊢
    linarith only [h, p, b]
  have fee : ∑ j ∈ range B, P.activeFee s z j = ∑ j ∈ I, P.fee (M j) := by
    unfold I; rw [sum_filter]; rfl
  rw [fee]
  refine le_trans ?_ (multi.trans ((mul_le_mul_of_nonneg_left P.total
    (Nat.cast_nonneg r)).trans bound))
  refine sum_le_sum fun j _ => ?_
  have := P.nonneg (M j)
  unfold Price.fee
  linarith [log_le_sub_one_of_pos (show 0 < 1+P.weight (M j) by positivity)]

theorem average (s : Source B L) (E : Finset (Choices B)) (hs : E.Nonempty)
    (hb : 0 < B) (hl : 0 < L) {a : ℕ} (ha : 0 < a) (hq : 3 ≤ q) (fit : 2^q ≤ B)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (dense : Dense E a δ) :
    avg E B (fun z j => P.fee (s.mult q z j)) ≤ 10*L + 6*δ*q := by
  let f := P.activeFee s
  let g (z : Choices B) (j : ℕ) := f (flip z j) j
  have loc : Local a (fun z j => g z j - f z j) := by
    intro z z' j h
    have e (u v : Choices B) (e : Same (j+a) u v) : f u j = f v j := by
      unfold f activeFee
      rw [s.mult_local q (e.shorten (Nat.le_add_right j a))]
      have both : s.Active u j ↔ s.Active v j := s.active_local ha e
      by_cases l : s.Active u j
      · simp [l, both.mp l]
      · simp [l, mt both.mpr l]
    exact congrArg₂ (· - ·) (e _ _ (h.flip_at j)) (e _ _ h)
  have hq' : 0 < q := by omega
  have cost := flip_avg hs hb ha hd hd' dense _ loc (show 0 < 2*(q:ℝ) by positivity)
    (by
      intro z j _
      exact abs_le.mpr (by
        dsimp only [g, f]
        constructor <;> linarith [P.active_bounds s z j hq', P.active_bounds s (flip z j) j hq']))
    (by intro z j _; simp [g])
  rw [avg_sub] at cost
  have one := avg_upper hs hb f (5*L) (fun z _ => P.active_sum s z hl hq fit)
  have both : avg E B (fun z j => P.fee (s.mult q z j)) ≤ avg E B (fun z j => f z j + g z j) := by
    apply avg_mono
    intro z _ j hj
    dsimp only [g, f]
    rcases s.active_pair z hj with h | h
    · have h0 : P.activeFee s z j = P.fee (s.mult q z j) := by simp [activeFee, h]
      rw [h0]; exact le_add_of_nonneg_right (P.active_bounds s (flip z j) j hq').1
    · have h1 : P.activeFee s (flip z j) j = P.fee (s.mult q z j) := by
        simp [activeFee, h, s.mult_flip]
      rw [h1]; exact le_add_of_nonneg_left (P.active_bounds s z j hq').1
  rw [avg_add] at both
  linarith

end Price
end Collatz.Digits
