module

public import CollatzProofs.Windows

/-! Transfer a conditional predictor to all possible block switches. The
magnitude and direction of the switch are charged, not guessed for free. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset
variable {B L q : ℕ}

lemma weighted_fibers (s : Finset ℕ) (n r : ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (maps : ∀ i ∈ s, f i < n)
    (count : ∀ y, (s.filter fun i => f i = y).card ≤ r) :
    ∑ i ∈ s, w (f i) ≤ r * ∑ j ∈ range n, w j := by
  rw [← sum_fiberwise_of_maps_to' (t := range n) (g := f)
    (fun i hi => mem_range.mpr (maps i hi)) w, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count i)) (hw i)

def back (q x d : ℕ) := (x+2^q-d%2^q)%2^q

private lemma back_spec (q x d : ℕ) : back q x d + d ≡ x [MOD 2^q] := by
  unfold Nat.ModEq back
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel
    ((Nat.mod_lt d (by positivity : 0 < 2^q)).le.trans (Nat.le_add_left _ _)), Nat.add_mod_right]

private lemma back_eq {q x y d : ℕ} (hx : x < 2^q) (h : (x+d)%2^q = y) :
    back q y d = x := by
  have hd : x+d ≡ y [MOD 2^q] := h ▸ (Nat.mod_modEq _ _).symm
  exact (Nat.ModEq.add_right_cancel' d ((back_spec q y d).trans hd.symm)).eq_of_lt_of_lt
    (Nat.mod_lt _ (by positivity)) hx

def plus (q : ℕ) (w : Pair) (m d : ℕ) : Pair :=
  ((w.1+d)%2^q, (w.2+m*d)%2^q)

def minus (q : ℕ) (w : Pair) (m d : ℕ) : Pair :=
  (back q w.1 d, back q w.2 (m*d))

private lemma inverse {v w : Pair} {m d : ℕ} (hv : v ∈ box q) (e : plus q v m d = w) :
    minus q w m d = v :=
  Prod.ext (back_eq (mem_box.mp hv).1 (congrArg Prod.fst e))
    (back_eq (mem_box.mp hv).2 (congrArg Prod.snd e))

namespace Source
variable (s : Source B L)

def Active (z : Choices B) (j : ℕ) : Prop := 0 < ones L (run (j*L) (s.start z))

lemma active_local {a : ℕ} (ha : 0 < a) {j : ℕ} {z z' : Choices B} (h : Same (j+a) z z') :
    s.Active z j ↔ s.Active z' j := by
  have le : j*L+L ≤ (j+a)*L := by
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ha) _
  unfold Active
  rw [ones_mod (run_mod (s.start_mod h) le)]

private lemma moved {z z' : Choices B} {j d : ℕ}
    (h : s.input z' = s.input z + 2^(j*L)*d) :
    s.start z' = s.start z + 2^(j*L)*(s.D*d) := by
  unfold start; rw [h]; ring

lemma active_pair (z : Choices B) {j : ℕ} (hj : j < B) :
    s.Active z j ∨ s.Active (flip z j) j := by
  obtain ⟨d, dp, dl, h | h⟩ := s.switch z hj
  · unfold Active
    rw [s.moved h]
    exact switch_active s.odd dp dl _ _
  · unfold Active
    rw [s.moved h]
    exact (switch_active s.odd dp dl _ _).symm

private lemma jump (q : ℕ) {z z' : Choices B} {j d : ℕ}
    (h : s.input z' = s.input z + 2^(j*L)*d) :
    plus q (s.record q z j) (s.mult q z j) d = s.record q z' j := by
  simp only [plus, record, cell, cut, advance, pair, mult, s.moved h, h,
    (block_switch (s.start z) s.D (j*L) d).2,
    Nat.add_mul_div_left _ _ (show 0 < 2^(j*L) by positivity),
    Nat.mod_add_mod]
  exact Prod.ext rfl (((Nat.mod_modEq _ (2^q)).mul_right d).add_left _)

lemma jump_pair (q : ℕ) (z : Choices B) {j : ℕ} (hj : j < B) :
    ∃ d ∈ Ico 1 (2^L),
      plus q (s.record q z j) (s.mult q z j) d = s.record q (flip z j) j ∨
      minus q (s.record q z j) (s.mult q z j) d = s.record q (flip z j) j := by
  obtain ⟨d, dp, dl, h⟩ := s.switch z hj
  refine ⟨d, mem_Ico.mpr ⟨dp, dl⟩, ?_⟩
  rcases h with h | h
  · exact Or.inl (s.jump q h)
  · have e := s.jump q h
    rw [s.mult_flip] at e
    exact Or.inr (inverse (cut_mem _ _) e)

end Source

namespace Signal
variable (P : Signal q)

private lemma fiber_sum (u d : ℕ) (hd : 0 < d) (f : ℕ → ℕ)
    (hf : ∀ m, f m < 2^q)
    (recover : ∀ m n, f m = f n → m*d ≡ n*d [MOD 2^q]) :
    ∑ m ∈ range (2^q), P.weight (u,f m) ≤ (d:ℝ)*2^q := by
  refine (weighted_fibers (range (2^q)) (2^q) d f (fun y => P.weight (u,y))
    (fun _ => (P.pos _).le) (fun i _ => hf i) ?_).trans
      (mul_le_mul_of_nonneg_left (P.total _) (by positivity))
  intro y
  by_cases h : ∃ i, f i = y
  · obtain ⟨i, rfl⟩ := h
    exact switch_fiber (m := 2^q) (z := i*d%2^q) hd _ fun j hj =>
      ⟨mem_range.mp (mem_filter.mp hj).1, recover _ _ (mem_filter.mp hj).2⟩
  · have e : (range (2^q)).filter (fun i => f i = y) = ∅ := by
      ext i; simp [show f i ≠ y from fun e => h ⟨i, e⟩]
    simp [e]

def both (w : Pair) (m d : ℕ) :=
  P.weight (plus q w m d) + P.weight (minus q w m d)

private lemma both_total (w : Pair) {d : ℕ} (hd : 0 < d) :
    ∑ m ∈ range (2^q), P.both w m d ≤ 2*d*(2:ℝ)^q := by
  have up := P.fiber_sum ((w.1+d)%2^q) d hd (fun m => (w.2+m*d)%2^q)
    (fun _ => Nat.mod_lt _ (by positivity)) (fun _ _ e => Nat.ModEq.add_left_cancel' _ e)
  have dn := P.fiber_sum (back q w.1 d) d hd (fun m => back q w.2 (m*d))
    (fun _ => Nat.mod_lt _ (by positivity)) (by
      intro m n e
      have h := back_spec q w.2 (m*d)
      rw [e] at h
      exact Nat.ModEq.add_left_cancel' _ (h.trans (back_spec _ _ _).symm))
  unfold both plus minus
  rw [sum_add_distrib]
  linarith

def charge (L : ℕ) : ℝ := 2 * 2^L * 2^L

def transfer (L : ℕ) (m : ℕ) (w : Pair) : ℝ :=
  (∑ d ∈ Ico 1 (2^L), P.both w m d) / charge L

lemma charge_pos (L : ℕ) : 0 < charge L := by unfold charge; positivity

lemma transfer_nonneg (L m : ℕ) (w : Pair) : 0 ≤ P.transfer L m w :=
  div_nonneg (sum_nonneg fun _ _ => (add_pos (P.pos _) (P.pos _)).le) (charge_pos L).le

lemma transfer_total (L : ℕ) (w : Pair) : ∑ m ∈ range (2^q), P.transfer L m w ≤ (2:ℝ)^q := by
  unfold transfer
  rw [sum_divide, div_le_iff₀ (charge_pos _), sum_comm]
  have h (d : ℕ) (hd : d ∈ Ico 1 (2^L)) :
      ∑ m ∈ range (2^q), P.both w m d ≤ 2*(2:ℝ)^L*2^q := by
    refine (P.both_total w (mem_Ico.mp hd).1).trans ?_
    have le : (d:ℝ) ≤ 2^L := by exact_mod_cast (mem_Ico.mp hd).2.le
    gcongr
  have e := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico] at e
  have hc : (↑(2^L-1 : ℕ):ℝ) ≤ 2^L := by exact_mod_cast (Nat.sub_le (2^L) 1)
  unfold charge
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*(2:ℝ)^L*2^q by positivity)
  exact e.trans (by linarith only [hm])

lemma transfer_hit (s : Source B L) (z : Choices B) {j : ℕ} (hj : j < B) :
    P.weight (s.record q (flip z j) j) / charge L ≤
      P.transfer L (s.mult q z j) (s.record q z j) := by
  obtain ⟨d, hd, h⟩ := s.jump_pair q z hj
  apply div_le_div_of_nonneg_right _ (charge_pos L).le
  refine le_trans ?_ (single_le_sum (f := P.both (s.record q z j) (s.mult q z j))
    (fun _ _ => (add_pos (P.pos _) (P.pos _)).le) hd)
  unfold both
  rcases h with h | h
  · rw [h]; exact le_add_of_nonneg_right (P.pos _).le
  · rw [h]; exact le_add_of_nonneg_left (P.pos _).le

end Signal
end Collatz.Digits
