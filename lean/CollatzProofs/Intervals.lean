module

public import CollatzProofs.Rotation

@[expose] public section
namespace Collatz

private lemma finalRun (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (s n : ℕ) :
    ∃ t ≤ n, ((t = 0 ∧ count f s n = 0) ∨
      ∃ k, t = k+1 ∧ count f s n = count f s k + 1) ∧
      ∀ i, t ≤ i → i < n → f (s+i) = 0 := by
  induction n with
  | zero => exact ⟨0, le_rfl, Or.inl ⟨rfl, count_zero _ _⟩, by intros; omega⟩
  | succ n ih =>
    by_cases e : f (s+n) = 0
    · obtain ⟨t, ht, hc, he⟩ := ih
      rw [count_succ, e, Nat.add_zero]
      refine ⟨t, by omega, hc, fun i lo hi => ?_⟩
      by_cases hl : i < n
      · exact he i lo hl
      · rwa [show i=n by omega]
    · have h1 : f (s+n) = 1 := by have := hf (s+n); omega
      exact ⟨n+1, le_rfl, Or.inr ⟨n, rfl, by rw [count_succ, h1]⟩, by intros; omega⟩

lemma lightBlock (f : ℕ → ℕ) (g M : ℕ) (hM : 0 < M) :
    ∃ j < M, count f (j*g) g ≤ count f 0 (M*g) / M := by
  by_contra! hn
  let b := count f 0 (M*g) / M + 1
  have lower (j : ℕ) (hj : j ≤ M) : j*b ≤ count f 0 (j*g) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul j g, count_add, Nat.zero_add]
      exact Nat.add_le_add (ih (by omega)) (hn j hj)
  exact (Nat.lt_mul_div_succ _ hM).not_ge (lower M le_rfl)

namespace Cycle
variable {q P : ℕ} (c : Cycle q P)

theorem agree_mod (a b u : ℕ) (matchBits : ∀ i < u, c.bit (a+i) = c.bit (b+i)) :
    c.v a ≡ c.v b [MOD 2^u] := by
  induction u generalizing a b with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ u ih =>
    have h0 : c.v a % 2 = c.v b % 2 := matchBits 0 (by omega)
    have h := ih (a+1) (b+1) (fun i hi => by
      rw [Nat.add_assoc, Nat.add_assoc b]
      exact matchBits (1+i) (by omega))
    have h₂ := h.mul_left' 2
    rw [← pow_succ', c.next, c.next, twice_step c.oddOffset, twice_step c.oddOffset, h0] at h₂
    have hc : Nat.Coprime (2^(u+1)) (3^(c.v b%2)) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ h₂)

lemma height_grow (a n : ℕ) :
    c.height (a+n) ≤ c.height a + (alpha-1)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(c.v (a+n+1)+q) ≤ 3*(c.v (a+n)+q) := by
      rw [c.next]; unfold step; split <;> omega
    have hr : 2*((c.v (a+n+1) : ℝ)+q) ≤ 3*((c.v (a+n):ℝ)+q) := by exact_mod_cast h
    have v1 := c.positive (a+n+1)
    have v2 := c.positive (a+n)
    have hh := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).2 hr
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_mul (by norm_num) (by positivity), log_two_self] at hh
    rw [← Nat.add_assoc, Nat.cast_succ]
    unfold height alpha at *
    linarith

private lemma short_of_height (i u : ℕ) (hu : c.height i ≤ (u:ℝ)) : c.v i < 2^u := by
  have hi := c.positive i
  have hd : Real.logb 2 ((2:ℝ)^u) = u := by rw [Real.logb_pow, log_two_self, mul_one]
  rw [← hd] at hu
  have hr : (c.v i:ℝ)+q ≤ (2:ℝ)^u :=
    (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).1 hu
  have hz : c.v i + q ≤ 2^u := by exact_mod_cast hr
  have := c.qpos
  omega

private lemma run_length {h : ℕ} (hp : 0 < h) (hlt : h < P)
    (s t u : ℕ) {Y : ℝ} (ha : c.height s ≤ Y) (hb : c.height (s+h) ≤ Y)
    (e : ∀ i < u, c.diff 0 h (s+(t+i)) = 0) :
    (u:ℝ) < Y+(alpha-1)*t := by
  have m := c.agree_mod (s+t) (s+t+h) u (fun i hi => by
    have he := e i hi
    simp only [diff, Nat.zero_add] at he
    rw [show s+t+i = s+(t+i) by omega, show s+t+h+i = h+(s+(t+i)) by omega]
    split at he <;> simp_all only [Nat.one_ne_zero])
  by_contra! hu
  have l := c.height_grow s t
  have r := c.height_grow (s+h) t
  rw [show s+h+t=s+t+h by omega] at r
  exact c.distinct (s+t) hp hlt
    (m.eq_of_lt_of_lt (c.short_of_height _ u (by linarith))
      (c.short_of_height _ u (by linarith)))

theorem interval {h : ℕ} (hp : 0 < h) (hlt : h < P)
    (s n : ℕ) {Y : ℝ} (ha : c.height s ≤ Y) (hb : c.height (s+h) ≤ Y) :
    (n:ℝ)+1 < (Y+1) * geom alpha (count (c.diff 0 h) s n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨t, ht, hc, he⟩ := finalRun (c.diff 0 h) (by
      intro i; unfold diff; split <;> decide) s n
    have hl := c.run_length hp hlt s t (n-t) ha hb (fun i hi => he (t+i) (by omega) (by omega))
    rw [Nat.cast_sub ht] at hl
    rcases hc with ⟨rfl, h0⟩ | ⟨k, rfl, hk⟩
    · rw [h0, geom]
      simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hl
      linarith
    · have hi := mul_lt_mul_of_pos_left (ih k (by omega)) alpha_pos
      rw [Nat.cast_succ] at hl
      rw [hk, geom]
      linarith

theorem all_shifts {h : ℕ} (hp : 0 < h) (hlt : h < P) :
    (P:ℝ) < (c.height 0 + 1 + alpha * c.distance h / 2) * geom alpha (c.distance h) := by
  have f := c.forward h hlt 0
  have z : (0:ℝ) ≤ (c.distance h:ℝ) / 2 * alpha :=
    mul_nonneg (by positivity) alpha_pos.le
  have hI := c.interval hp hlt 0 P (le_add_of_nonneg_right z) f
  unfold distance at *
  linarith

lemma height_mod {a b : ℕ} (e : a ≡ b [MOD P]) : c.height a = c.height b := by
  unfold height
  rw [← c.periodic.map_mod_nat a, ← c.periodic.map_mod_nat b, show a%P=b%P from e]

private lemma mult_height {h : ℕ} (hlt : h < P) (k : ℕ) :
    let d := (c.distance h:ℝ)/2 * alpha
    c.height (k*h) ≤ c.height 0 + k*d ∧
    ∀ i, c.height i ≤ c.height (i+k*h) + k*d := by
  dsimp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_succ]
    constructor
    · linarith [c.forward h hlt (k*h), ih.1]
    · intro i
      rw [← Nat.add_assoc]
      linarith [c.backward h (i+k*h), ih.2 i]

def order (P h : ℕ) : ℕ := P / P.gcd h

include c in
lemma order_gt {h : ℕ} (hp : 0 < h) (hlt : h < P) : 1 < order P h := by
  have hg := Nat.gcd_pos_of_pos_left h c.periodPos
  have e : order P h * P.gcd h = P := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have le := Nat.le_of_dvd hp (Nat.gcd_dvd_right P h)
  exact Nat.lt_of_mul_lt_mul_right (a := P.gcd h) (by rw [Nat.one_mul, e]; omega)

private lemma orbit_height {h : ℕ} (hp : 0 < h) (hlt : h < P)
    {x : ℕ} (hd : P.gcd h ∣ x) :
    c.height x ≤ c.height 0 + (↑(order P h / 2) : ℝ) * ((c.distance h:ℝ)/2 * alpha) := by
  let g := P.gcd h
  let M := order P h
  let d := h/g
  have eP : g*M = P := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eh : g*d = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hM : 1 < M := c.order_gt hp hlt
  have cop : d.Coprime M :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left h c.periodPos)).symm
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hM
  obtain ⟨j, hj⟩ := hd
  change x = g*j at hj
  let k := (b*j)%M
  have hk : k < M := Nat.mod_lt _ (by omega)
  have em : k*h ≡ x [MOD P] := by
    have inv : d*b ≡ 1 [MOD M] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hM] using hb
    have ek : k ≡ b*j [MOD M] := Nat.mod_modEq _ _
    have e := (ek.mul_left d).trans (by
      rw [← Nat.mul_assoc]
      simpa using inv.mul_right j : d*(b*j) ≡ j [MOD M])
    have eq := e.mul_left' g
    rw [eP, ← Nat.mul_assoc, eh, Nat.mul_comm h, ← hj] at eq
    exact eq
  have hn : M*h ≡ 0 [MOD P] := by
    have eq : M*h = P*d := by
      calc
        M*h = M*(g*d) := by rw [eh]
        _ = (g*M)*d := by ring
        _ = _ := by rw [eP]
    rw [eq]
    simp [Nat.ModEq]
  have hpos : 0 ≤ (c.distance h:ℝ)/2 * alpha := mul_nonneg (by positivity) alpha_pos.le
  rw [← c.height_mod em]
  by_cases le : k ≤ M/2
  · exact (c.mult_height hlt k).1.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hpos) _)
  · have le' : M-k ≤ M/2 := by omega
    have bck := (c.mult_height hlt (M-k)).2 (k*h)
    rw [← Nat.add_mul, Nat.add_sub_of_le hk.le, c.height_mod hn] at bck
    exact bck.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le') hpos) _)

theorem order_bound {h : ℕ} (hp : 0 < h) (hlt : h < P) :
    ((P.gcd h):ℝ) <
      (c.height 0 + 1 + (↑(order P h / 2) : ℝ) * (alpha * c.distance h / 2)) *
        geom alpha (c.distance h / order P h) := by
  let g := P.gcd h
  let M := order P h
  have eP : M*g = P := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hM : 1 < M := c.order_gt hp hlt
  obtain ⟨j, _, hj⟩ := lightBlock (c.diff 0 h) g M (by omega)
  rw [eP] at hj
  have e := c.interval hp hlt (j*g) g (c.orbit_height hp hlt (Nat.dvd_mul_left _ _))
    (c.orbit_height hp hlt (dvd_add (Nat.dvd_mul_left _ _) (Nat.gcd_dvd_right _ _)))
  have hp0 : 0 ≤ c.height 0 := Real.logb_nonneg (by norm_num) (by
    have := c.positive 0; exact_mod_cast (show 1 ≤ c.v 0 + q by omega))
  have pos := alpha_pos
  have hg := geom_mono alpha_pos (le_refl _) hj
  have le := e.trans_le (mul_le_mul_of_nonneg_left hg (by positivity))
  change (g:ℝ) < _
  unfold distance at le ⊢
  dsimp [M] at le
  linarith

end Cycle
end Collatz
