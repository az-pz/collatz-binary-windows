module

public import CollatzProofs.Merge
public import CollatzProofs.Powers
public import CollatzProofs.Scales

/-! Put a prescribed leading word in front of all the coalescing suffixes,
and route them to a common power-of-two multiple of the target. -/

@[expose] public section
namespace Collatz
open Finset

def Begins (p u : ℕ) : Prop := ∃ w : Block, u = w.put p

lemma Begins.extend {p u : ℕ} (h : Begins p u) (w : Block) : Begins p (w.put u) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨v.cat w, (Block.cat_put _ _ _).symm⟩

lemma Begins.le {p u : ℕ} (h : Begins p u) : p ≤ u := by
  obtain ⟨v, rfl⟩ := h
  exact v.put_le p

lemma split_word {p u t : ℕ} (lo : p*2^t ≤ u) (hi : u < (p+1)*2^t) :
    ∃ w : Block, w.len = t ∧ u = w.put p := by
  rw [Nat.succ_mul] at hi
  refine ⟨⟨t, u-p*2^t, by omega⟩, rfl, ?_⟩
  change u = u-p*2^t + 2^t*p
  rw [mul_comm (2^t), Nat.sub_add_cancel lo]

lemma reverse_rise {x y k : ℕ} (h : 3^k * (x+1) = 2^k * (y+1)) : run k x = y := by
  have hc : Nat.Coprime (2^k) (3^k) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨v, ev⟩ := hc.dvd_of_dvd_mul_left
    (show 2^k ∣ 3^k * (x+1) by rw [h]; exact dvd_mul_right _ _)
  have hv : 0 < v := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ev; omega
  rw [ev, show 3^k * (2^k * v) = 2^k * (3^k * v) by ring] at h
  have e := Nat.mul_left_cancel (by positivity : 0 < 2^k) h
  rw [show x = 2^k*v - 1 by omega, run_rise _ _ hv, e, Nat.add_sub_cancel]

private lemma bridge {x y j e : ℕ}
    (h : 3^j * (x + 2^e) = 2^(e+j) * (y+1)) : run (e+j) x = y := by
  have hc : Nat.Coprime (2^e) (3^j) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  rw [pow_add, mul_assoc] at h
  have d := hc.dvd_of_dvd_mul_left
    (show 2^e ∣ 3^j * (x + 2^e) by rw [h]; exact dvd_mul_right _ _)
  obtain ⟨v, rfl⟩ := (Nat.dvd_add_left (dvd_refl _)).mp d
  rw [run_add, run_halves]
  apply reverse_rise
  apply Nat.mul_left_cancel (by positivity : 0 < 2^e)
  linarith only [h]

lemma approximate_window {a u p t k x y : ℕ}
    (l : p*a < k) (h : k < (p+1)*a) (e : a*u + x = 2^t*k + y)
    (hx : x < 2^t) (hy : y < 2^t) : p*2^t ≤ u ∧ u < (p+1)*2^t := by
  have hl := Nat.mul_le_mul_left (2^t) (show p*a+1 ≤ k from l)
  have hh := Nat.mul_le_mul_left (2^t) (show k+1 ≤ (p+1)*a from h)
  have lo : p*2^t ≤ u := Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (a := a)
    (by linarith only [hl, hx, e, Nat.zero_le y]))
  have hi : u < (p+1)*2^t := Nat.lt_of_mul_lt_mul_left (a := a)
    (by linarith only [hh, hy, e, Nat.zero_le x])
  exact ⟨lo, hi⟩

private lemma choose_high {A b p : ℕ} (ha : A%3 ≠ 0) (hb : b%3 ≠ 0) (hp : 0 < p)
    (d r s : ℕ) :
    ∃ c, ∀ N, ∃ v f, N ≤ f ∧ Begins p (r+2^d*v) ∧ run c (A+3^s*v) = 2^f*b := by
  have bp : 0 < b := by omega
  obtain ⟨e, _, hE⟩ := target_power (by decide : 1%3 ≠ 0) ha s 1
  rw [mul_one] at hE
  obtain ⟨j, l, _, lo, hi⟩ := leading_scales hp bp s
  let a := 3^(s+j)
  let rhs := 3^j*(A+2^e)
  let c₁ := 2^d*rhs
  let c₂ := a*r+2^(d+e+j)
  refine ⟨e+j, fun N => ?_⟩
  obtain ⟨f, hf, hF⟩ := target_power hb (by decide : 1%3 ≠ 0) (s+j)
    (max (max N rhs) (l + max c₁ c₂))
  let t := f-l
  obtain ⟨hn, hr⟩ := max_le_iff.mp (max_le_iff.mp hf).1
  have hl := (max_le_iff.mp hf).2
  have hl' : l ≤ f := (Nat.le_add_right _ _).trans hl
  have small : c₁ < 2^t ∧ c₂ < 2^t := by
    have ht : max c₁ c₂ ≤ t := Nat.le_sub_of_add_le' hl
    exact ⟨((max_le_iff.mp ht).1).trans_lt Nat.lt_two_pow_self,
      ((max_le_iff.mp ht).2).trans_lt Nat.lt_two_pow_self⟩
  let lhs := 2^(e+j)*(2^f*b+1)
  have hR : a ∣ rhs := by
    unfold a rhs
    rw [add_comm s j, pow_add, add_comm A]
    exact Nat.mul_dvd_mul_left _ hE
  have hL : a ∣ lhs := dvd_mul_of_dvd_right hF _
  have le : rhs ≤ lhs := calc
    rhs ≤ f := hr
    _ ≤ 2^f := Nat.lt_two_pow_self.le
    _ ≤ 2^f*b+1 := (Nat.le_mul_of_pos_right _ bp).trans (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨v, hv⟩ := Nat.dvd_sub hL hR
  have eq : a*v + rhs = lhs := by omega
  have link : 3^j * (A + 3^s*v + 2^e) = 2^(e+j) * (2^f*b+1) := by
    unfold a rhs lhs at eq
    rw [pow_add 3 s] at eq
    linarith only [eq]
  refine ⟨v, f, hn, ?_, bridge link⟩
  have ef : f = t+l := (Nat.sub_add_cancel hl').symm
  have scale : 2^t ≤ 2^(d+e+j+t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  suffices p*2^(d+e+j+t) ≤ r+2^d*v ∧ r+2^d*v < (p+1)*2^(d+e+j+t) by
    obtain ⟨w, _, hw⟩ := split_word this.1 this.2
    exact ⟨w, hw⟩
  refine approximate_window (a := a) lo hi ?_ (small.1.trans_le scale) (small.2.trans_le scale)
  unfold c₁ c₂
  have h := congrArg (2^d * ·) eq
  unfold lhs at h
  rw [ef] at h
  simp only [pow_add] at h ⊢
  linarith only [h]

/-- For every prescribed lower bound on the final halving stretch there
is a common high part with a uniformly bounded initial trajectory. -/
theorem family_targets (F : Finset Block) {p b : ℕ} (hp : 0 < p) (hb : b%3 ≠ 0) :
    ∃ C, ∀ N, ∃ u f, N ≤ f ∧ Begins p u ∧
      ∀ w ∈ F, ∃ t ≤ C, run t (w.put u) = 2^f*b := by
  obtain ⟨d, r, A, s, _, _, ha, same⟩ := coalesce F
  obtain ⟨c, h⟩ := choose_high ha hb hp d r s
  refine ⟨F.sup Block.len + d + c, fun N => ?_⟩
  obtain ⟨v, f, hf, hu, he⟩ := h N
  refine ⟨r+2^d*v, f, hf, hu, fun w hw => ⟨w.len+d+c, ?_, ?_⟩⟩
  · have : w.len ≤ F.sup Block.len := le_sup hw
    omega
  · rw [run_add, same w hw, he]

theorem unit_extension {p : ℕ} (hp : 0 < p) :
    ∃ b, Begins p b ∧ b%3 ≠ 0 ∧ ∃ n, run n b = 1 := by
  let a : Block := ⟨1, 0, by decide⟩
  let b : Block := ⟨1, 1, by decide⟩
  obtain ⟨_, h⟩ := family_targets {a,b} hp (by decide : 1%3 ≠ 0)
  obtain ⟨u, f, _, pre, h⟩ := h 0
  obtain ⟨w, hw, hu⟩ : ∃ w ∈ ({a,b} : Finset Block), w.put u % 3 ≠ 0 := by
    by_cases e : a.put u % 3 = 0
    · refine ⟨b, by simp, ?_⟩
      simp only [a, b, Block.put, pow_one] at e ⊢
      omega
    · exact ⟨a, by simp, e⟩
  obtain ⟨t, _, hit⟩ := h w hw
  exact ⟨w.put u, pre.extend w, hu, t+f, by rw [run_add, hit, run_halves]⟩

end Collatz
