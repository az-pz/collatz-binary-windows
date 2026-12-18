module

public import CollatzProofs.Pack

/-! A finite iteration of the score improvement excludes large biased
subsets. All scales are fixed before the block count and gap are chosen. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real
variable {k B L a : ℕ} {τ : ℝ}

structure Scheme (k : ℕ) (τ : ℝ) where
  γ : ℝ
  δ : ℝ
  r : ℕ
  base : ℕ
  hk : 0 < k
  ht : 0 < τ
  ht' : τ ≤ 1/2
  rate : γ = τ^2/k
  gp : 0 < γ
  dp : 0 < δ
  d1 : 6*δ ≤ τ
  d2 : 12*δ ≤ γ
  rp : 0 < r
  ratio : 2 < γ*r
  base3 : 3 ≤ base
  wide : 28 ≤ γ*base
  trim : (k:ℝ) ≤ τ*base

private lemma scheme_exists (hk : 0 < k) (ht : 0 < τ) (ht' : τ ≤ 1/2) :
    Nonempty (Scheme k τ) := by
  let γ := τ^2/k
  have gp : 0 < γ := by unfold γ; positivity
  let δ := min (τ/6) (γ/12)
  have dp : 0 < δ := lt_min (by positivity) (by positivity)
  have d1 : 6*δ ≤ τ := by linarith [show δ ≤ τ/6 from min_le_left _ _]
  have d2 : 12*δ ≤ γ := by linarith [show δ ≤ γ/12 from min_le_right _ _]
  obtain ⟨r, hr⟩ := exists_nat_gt (2/γ)
  have rp := Nat.cast_pos.mp (lt_trans (by positivity) hr)
  rw [div_lt_iff₀ gp] at hr
  obtain ⟨a, ha⟩ := exists_nat_ge (max 3 (max (28/γ) ((k:ℝ)/τ)))
  obtain ⟨h3, e⟩ := max_le_iff.mp ha
  obtain ⟨w, t⟩ := max_le_iff.mp e
  rw [div_le_iff₀ gp] at w
  rw [div_le_iff₀ ht] at t
  exact ⟨⟨γ, δ, r, a, hk, ht, ht', rfl, gp, dp, d1, d2, rp, by linarith,
    by exact_mod_cast h3, by linarith, by linarith⟩⟩

namespace Scheme
variable (p : Scheme k τ)

def biggest : ℕ := p.r ^ p.r * p.base

private lemma grow (T : Test k) (s : Source B L) (E : Finset (Choices B))
    (hs : E.Nonempty) (hb : 0 < B) (hl : 0 < L) (bad : T.Biased s E τ)
    (ha : p.base ≤ a) (fit : 2^(a*L) ≤ B)
    (ends : 2*(a:ℝ) ≤ τ*B) (edge : 8*(p.r:ℝ)*a ≤ p.γ*B)
    (dense : Dense E a p.δ) (C : Code (a*L)) :
    ∃ C' : Code ((p.r*a)*L), (p.r:ℝ)*(C.score s E + p.γ*((a*L:ℕ):ℝ)) ≤ C'.score s E := by
  have h3 := p.base3.trans ha
  have ap : 0 < a := by omega
  have aq : a ≤ a*L := Nat.le_mul_of_pos_right _ hl
  have hq := h3.trans aq
  have dsmall : p.δ ≤ 1/2 := by linarith [p.d1, p.ht']
  have crop : (k:ℝ) ≤ τ*(a*L) := by
    rw [← Nat.cast_mul]
    exact p.trim.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ha.trans aq)) p.ht.le)
  let P := T.predictor p.hk (a*L) p.ht p.ht'
  have strong : 3*p.γ*((a*L:ℕ):ℝ) ≤
      avg E B (fun z j => log (P.weight (s.record (a*L) (flip z j) j))) := by
    rw [p.rate, Nat.cast_mul]
    exact T.switched_gain s E hs hb hl p.hk ap p.ht p.ht' p.dp dsmall p.d1 dense bad ends crop
  have pay := (C.price P L).average s E hs hb hl ap hq fit p.dp dsmall dense
  have cheap := pay.trans (show 10*(L:ℝ)+6*p.δ*((a*L:ℕ):ℝ) ≤ 10*L+p.γ*((a*L:ℕ):ℝ)/2 by
    linarith only [mul_le_mul_of_nonneg_right p.d2 (Nat.cast_nonneg (a*L))])
  have wide : 28*(L:ℝ) ≤ p.γ*((a*L:ℕ):ℝ) := by
    have h := p.wide.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) p.gp.le)
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  have gain := C.conditional_gain P s E hs hb hl p.γ strong cheap wide
  rw [Nat.mul_assoc]
  refine ⟨Code.mixed (C.conditional P L) p.r, ?_⟩
  have out := Code.mixed_score (C.conditional P L) s E hs hb (C.smooth P L)
    (by omega) p.ratio.le edge
  rw [Nat.cast_mul] at gain ⊢
  linarith only [out, mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg p.r)]

private lemma impossible (T : Test k) (s : Source B L) (E : Finset (Choices B))
    (hs : E.Nonempty) (hb : 0 < B) (hl : 0 < L) (bad : T.Biased s E τ)
    (fit : 2^(p.biggest*L) ≤ B) (ends : 2*(p.biggest:ℝ) ≤ τ*B)
    (edge : 8*(p.r:ℝ)*p.biggest ≤ p.γ*B) (dense : Dense E p.biggest p.δ) : False := by
  let len (i : ℕ) := p.r^i * p.base
  have build (i : ℕ) (hi : i ≤ p.r) :
      ∃ C : Code (len i * L), (i:ℝ)*p.γ*((len i*L:ℕ):ℝ) ≤ C.score s E := by
    induction i with
    | zero =>
      refine ⟨Code.flat _, ?_⟩
      simp [Code.score, Code.flat, avg]
    | succ i ih =>
      obtain ⟨C, good⟩ := ih (by omega)
      have low : p.base ≤ len i := Nat.le_mul_of_pos_left _ (Nat.pow_pos p.rp)
      have high : len i ≤ p.biggest :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.rp (by omega))
      have high' : (len i:ℝ) ≤ p.biggest := Nat.cast_le.mpr high
      have f := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right L high)).trans fit
      have d : Dense E (len i) p.δ := by
        unfold Dense at dense ⊢
        by_cases h : 0 ≤ B*log 2 - log E.card
        · exact (mul_le_mul_of_nonneg_right high' h).trans dense
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans
            (by positivity)
      have cost := (mul_le_mul_of_nonneg_left high' (show 0 ≤ 8*(p.r:ℝ) by positivity)).trans edge
      obtain ⟨C', score⟩ := p.grow T s E hs hb hl bad low f (by linarith) cost d C
      rw [show len (i+1) = p.r * len i by unfold len; rw [pow_succ', mul_assoc]]
      refine ⟨C', ?_⟩
      conv_lhs => rw [Nat.cast_succ, Nat.mul_assoc, Nat.cast_mul p.r]
      linarith only [score, mul_le_mul_of_nonneg_left good (Nat.cast_nonneg p.r)]
  obtain ⟨C, high⟩ := build p.r le_rfl
  have lp : 0 < len p.r * L :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos p.rp) (lt_of_lt_of_le (by decide) p.base3)) hl
  exact (mul_lt_mul_of_pos_right p.ratio (Nat.cast_pos.mpr lp)).not_ge
    (by rw [mul_comm p.γ]; exact high.trans (C.score_cap s E hs hb))

private lemma cutoff :
    ∃ N : ℕ, ∀ B ≥ N, 0 < B ∧ 2*(p.biggest:ℝ) ≤ τ*B ∧ 8*(p.r:ℝ)*p.biggest ≤ p.γ*B := by
  obtain ⟨N, hn⟩ := exists_nat_ge (max (2*(p.biggest:ℝ)/τ) (8*(p.r:ℝ)*p.biggest/p.γ))
  refine ⟨N+1, fun B h => ⟨by omega, ?_⟩⟩
  have e : (N:ℝ) ≤ B := by exact_mod_cast (show N ≤ B by omega)
  obtain ⟨a, b⟩ := max_le_iff.mp (hn.trans e)
  rw [div_le_iff₀ p.ht] at a
  rw [div_le_iff₀ p.gp] at b
  exact ⟨by linarith, by linarith⟩

end Scheme

private lemma fit_scales {m : ℕ} (hm : 0 < m) (hb : 0 < B)
    (le : (L:ℝ) ≤ (1/(m:ℝ)) * logb 2 B) : 2^(m*L) ≤ B := by
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at le
  suffices (2:ℝ)^(m*L) ≤ B by exact_mod_cast this
  apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [logb_pow, log_two_self, mul_one, Nat.cast_mul, mul_comm]
  exact le

/-- Exponentially few choices can have a prescribed positive correlation
with any bounded test centered on the output. Quantifiers are uniform in
the signal, the block pairs, and both affine parameters. -/
theorem exponential_tail (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∃ N : ℕ, ∀ B ≥ N, ∀ L : ℕ, 0 < L →
      (L:ℝ) ≤ c * logb 2 B → ∀ (s : Source B L) (T : Test k) (E : Finset (Choices B)),
      (∀ z ∈ E, ε*B*L ≤ ∑ i ∈ range (B*L), T.score (s.pair z) i) →
      (E.card:ℝ) ≤ (2:ℝ)^((1-η)*B) := by
  let t := min (ε/8) (1/2)
  have tp : 0 < t := lt_min (by positivity) (by norm_num)
  obtain ⟨p⟩ := scheme_exists hk tp (min_le_right _ _)
  have mp : 0 < p.biggest :=
    Nat.mul_pos (Nat.pow_pos p.rp) (lt_of_lt_of_le (by decide) p.base3)
  let η := p.δ^2 / (p.biggest:ℝ)
  have ep : 0 < η := div_pos (pow_pos p.dp _) (by positivity)
  obtain ⟨N, cut⟩ := p.cutoff
  refine ⟨1/(p.biggest:ℝ), by positivity, η, ep, N, ?_⟩
  intro B hB L hl hL s T E h
  obtain ⟨hb, ends, edge⟩ := cut B hB
  by_contra! large
  have size := log_lt_log (by positivity) large
  rw [log_rpow (by norm_num)] at size
  have hs : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_trans (by positivity) large))
  have bad : T.Biased s E t := by
    intro z hz
    have l : 8*t ≤ ε := by linarith [show t ≤ ε/8 from min_le_left _ _]
    exact le_trans (by gcongr) (h z hz)
  have dense : Dense E p.biggest p.δ := by
    have h1 : (B:ℝ)*log 2 - log E.card ≤ η*B := by
      have l := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log2_bounds])
        (show 0 ≤ η*(B:ℝ) by positivity)
      linarith
    unfold Dense
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc, show (p.biggest:ℝ)*η = p.δ^2 from mul_div_cancel₀ _ (by positivity)]
  exact p.impossible T s E hs hb hl bad (fit_scales mp hb hL) ends edge dense

end Collatz.Digits
