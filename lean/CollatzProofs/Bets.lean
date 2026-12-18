module

public import CollatzProofs.Sparse

/-! Finite logarithmic weights. Bets whose next increment has mean zero
given the past have mean one. Average over residue classes to account for
overlapping length-`a` windows. All logarithms of weights are natural. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real
variable {Ω : Type}

lemma sum_divide (s : Finset Ω) (f : Ω → ℝ) (a : ℝ) :
    ∑ x ∈ s, f x / a = (∑ x ∈ s, f x) / a := by
  simp only [div_eq_mul_inv, sum_mul]

lemma log_sum_bound (s : Finset Ω) (f : Ω → ℝ) (p : ℝ) (hp : 0 < p)
    (hf : ∀ x ∈ s, 0 < f x) (hs : ∑ x ∈ s, f x ≤ s.card * p) :
    ∑ x ∈ s, log (f x) ≤ s.card * log p := by
  have point (x : Ω) (hx : x ∈ s) : p * log (f x) ≤ f x - p + p * log p := by
    have h := log_le_sub_one_of_pos (div_pos (hf x hx) hp)
    rw [log_div (hf x hx).ne' hp.ne'] at h
    have l := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub p (_ / _) 1, mul_div_cancel₀ _ hp.ne'] at l
    linarith
  have h := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

private lemma gain {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hx : |x| ≤ 1) :
    0 < 1+t*x ∧ t*x-2*t^2 ≤ log (1+t*x) := by
  have h : |t*x| ≤ t := by rw [abs_mul, abs_of_pos ht]; nlinarith
  have lo : 1/2 ≤ 1+t*x := by linarith [(abs_le.mp h).1]
  have hp : 0 < 1+t*x := by linarith
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have l := mul_le_mul_of_nonneg_left hlog hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at l
  have sq : (t*x)^2 ≤ t^2 := by nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]
  refine ⟨hp, (mul_le_mul_iff_right₀ hp).mp ?_⟩
  linarith only [sq, l, mul_le_mul_of_nonneg_right lo (sq_nonneg t)]

def Fair (s : Finset Ω) (a N : ℕ) (t : ℝ) (f : Ω → ℕ → ℝ) : Prop :=
  ∀ j < N, ∀ I : Finset ℕ, (∀ i ∈ I, i+a ≤ j) →
    ∑ x ∈ s, f x j * ∏ i ∈ I, (1+t*f x i) = 0

private lemma fair_product {a N : ℕ} {s : Finset Ω} {t : ℝ} {f : Ω → ℕ → ℝ}
    (h : Fair s a N t f) (I : Finset ℕ) (r : ℕ) (sub : ∀ i ∈ I, i < N ∧ i%a = r) :
    ∑ x ∈ s, ∏ i ∈ I, (1+t*f x i) = s.card := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert j I hj ih =>
    have nj : j ∉ I := fun e => (hj _ e).false
    have ej := sub j (mem_insert_self _ _)
    have ei := fun i hi => sub i (mem_insert_of_mem hi)
    have sep (i : ℕ) (hi : i ∈ I) : i+a ≤ j := by
      have lt := hj i hi
      have d := (Nat.modEq_iff_dvd' lt.le).mp (show i ≡ j [MOD a] from
        (ei i hi).2.trans ej.2.symm)
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d
      omega
    simp only [prod_insert nj, add_mul, one_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rw [ih ei, h j ej.1 I sep, mul_zero, add_zero]

def bet (a N : ℕ) (t : ℝ) (f : Ω → ℕ → ℝ) (x : Ω) : ℝ :=
  (∑ r ∈ range a, ∏ i ∈ range N with i%a = r, (1+t*f x i)) / a

lemma bet_fair {a N : ℕ} {s : Finset Ω} {t : ℝ} {f : Ω → ℕ → ℝ}
    (ha : 0 < a) (h : Fair s a N t f) : ∑ x ∈ s, bet a N t f x = s.card := by
  unfold bet
  rw [sum_divide, sum_comm]
  have e (r : ℕ) : ∑ x ∈ s, ∏ i ∈ range N with i%a = r, (1+t*f x i) = s.card :=
    fair_product h _ r fun _ hi => by simpa using hi
  simp only [e, sum_const, card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma bet_gain {a N : ℕ} {t : ℝ} {f : Ω → ℕ → ℝ} (ha : 0 < a)
    (ht : 0 < t) (ht' : t ≤ 1/2) (x : Ω) (hf : ∀ i < N, |f x i| ≤ 1) :
    0 < bet a N t f x ∧
      t * (∑ i ∈ range N, f x i) - N * (2*t^2) ≤ a * log (bet a N t f x) := by
  let I (r : ℕ) := (range N).filter (fun i => i%a = r)
  let F (r : ℕ) := ∏ i ∈ I r, (1+t*f x i)
  have hp (r : ℕ) (i : ℕ) (hi : i ∈ I r) := gain ht ht' (hf i (mem_range.mp (mem_filter.mp hi).1))
  have fp (r : ℕ) : 0 < F r := prod_pos fun i hi => (hp r i hi).1
  have ap : 0 < (a:ℝ) := by positivity
  have bpos : 0 < bet a N t f x := div_pos
    (sum_pos (fun i _ => fp i) (nonempty_range_iff.mpr ha.ne')) ap
  refine ⟨bpos, ?_⟩
  have bound := log_sum_bound (range a) F _ bpos (fun i _ => fp i) (by
    rw [card_range]
    change ∑ i ∈ range a, F i ≤ (a:ℝ) * ((∑ i ∈ range a, F i) / a)
    rw [mul_div_cancel₀ _ ap.ne'])
  rw [card_range] at bound
  have each (r : ℕ) (_ : r ∈ range a) :
      ∑ i ∈ I r, (t*f x i-2*t^2) ≤ log (F r) := by
    unfold F
    rw [log_prod (fun i hi => (hp r i hi).1.ne')]
    exact sum_le_sum fun i hi => (hp r i hi).2
  have total := (sum_le_sum each).trans bound
  have partition := sum_fiberwise_of_maps_to (s := range N) (t := range a) (g := fun i => i%a)
    (fun i _ => mem_range.mpr (Nat.mod_lt i ha)) (fun i => t*f x i-2*t^2)
  unfold I at total
  rwa [partition, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at total

def avg (s : Finset Ω) (B : ℕ) (f : Ω → ℕ → ℝ) : ℝ :=
  (∑ x ∈ s, ∑ j ∈ range B, f x j) / (s.card * (B:ℝ))

variable {s : Finset Ω} {B : ℕ}

lemma avg_mono {f g : Ω → ℕ → ℝ} (h : ∀ x ∈ s, ∀ i < B, f x i ≤ g x i) :
    avg s B f ≤ avg s B g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x hx =>
    sum_le_sum fun i hi => h x hx i (mem_range.mp hi)) (by positivity)

lemma avg_const (hs : s.Nonempty) (hb : 0 < B) (c : ℝ) :
    avg s B (fun _ _ => c) = c := by
  have := card_pos.mpr hs
  simp only [avg, sum_const, card_range, nsmul_eq_mul]
  field_simp

lemma avg_add (s : Finset Ω) (B : ℕ) (f g : Ω → ℕ → ℝ) :
    avg s B (fun x j => f x j + g x j) = avg s B f + avg s B g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (s : Finset Ω) (B : ℕ) (f g : Ω → ℕ → ℝ) :
    avg s B (fun x j => f x j - g x j) = avg s B f - avg s B g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_mul (s : Finset Ω) (B : ℕ) (c : ℝ) (f : Ω → ℕ → ℝ) :
    avg s B (fun x j => c * f x j) = c * avg s B f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_lower (hs : s.Nonempty) (hb : 0 < B) (f : Ω → ℕ → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, c*B ≤ ∑ i ∈ range B, f x i) : c ≤ avg s B f := by
  have := card_pos.mpr hs
  rw [avg, le_div_iff₀ (by positivity)]
  have l := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at l
  linarith

lemma avg_upper (hs : s.Nonempty) (hb : 0 < B) (f : Ω → ℕ → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, ∑ i ∈ range B, f x i ≤ c*B) : avg s B f ≤ c := by
  have := card_pos.mpr hs
  rw [avg, div_le_iff₀ (by positivity)]
  have l := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at l
  linarith

end Collatz.Digits
