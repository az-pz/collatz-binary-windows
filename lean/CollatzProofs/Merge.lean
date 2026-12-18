module

public import CollatzProofs.Orbit

/-! Simultaneous coalescence on a binary cylinder. A single high part is
selected *after* a finite family of possible suffixes has been fixed. -/

@[expose] public section
namespace Collatz
open Finset

structure Block where
  len : ℕ
  val : ℕ
  valid : val < 2^len
  deriving DecidableEq

namespace Block

def put (w : Block) (u : ℕ) := w.val + 2^w.len*u

def empty : Block := ⟨0, 0, by decide⟩

@[simp] lemma empty_put (u : ℕ) : empty.put u = u := by simp [empty, put]

lemma join_lt {a b i j : ℕ} (ha : a < 2^i) (hb : b < 2^j) :
    a + 2^i*b < 2^(i+j) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_left (2^i) (show b+1 ≤ 2^j from hb)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-- Read `v` first, then `w` (from most to least significant digit). -/
def cat (v w : Block) : Block :=
  ⟨w.len + v.len, w.put v.val, join_lt w.valid v.valid⟩

@[simp] lemma cat_put (v w : Block) (u : ℕ) : (v.cat w).put u = w.put (v.put u) := by
  simp only [cat, put, pow_add]
  ring

lemma put_le (w : Block) (u : ℕ) : u ≤ w.put u :=
  (Nat.le_mul_of_pos_left u (show 0 < 2^w.len by positivity)).trans (Nat.le_add_left _ _)

end Block

private lemma prescribe (a p j t : ℕ) (ht : t < 2^j) :
    ∃ r < 2^j, (a + 3^p*r) % 2^j = t := by
  let f : Fin (2^j) → Fin (2^j) := fun x =>
    ⟨(a + 3^p*x.val) % 2^j, Nat.mod_lt _ (by positivity)⟩
  have inj : Function.Injective f := by
    intro x y h
    have hm : a + 3^p*x.val ≡ a + 3^p*y.val [MOD 2^j] := congrArg Fin.val h
    have hc : Nat.Coprime (2^j) (3^p) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' a hm)).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨r, h⟩ := Finite.surjective_of_injective inj ⟨t, ht⟩
  exact ⟨r.val, r.isLt, congrArg Fin.val h⟩

private lemma restrict_form (a p d r v : ℕ) :
    run d (a + 3^p * (r + 2^d*v)) =
      run d (a + 3^p*r) + 3^(p + ones d (a + 3^p*r))*v := by
  rw [show a + 3^p * (r + 2^d*v) = a + 3^p*r + 2^d*(3^p*v) by ring, run_lift, pow_add]
  ring

private def Join (a p b l : ℕ) : Prop :=
  ∃ d r, r < 2^d ∧ ∀ v,
    run d (a + 3^p*(r + 2^d*v)) = run d (b + 3^l*(r + 2^d*v))

private lemma Join.symm {a p b l : ℕ} (h : Join a p b l) : Join b l a p := by
  obtain ⟨d, r, hr, e⟩ := h
  exact ⟨d, r, hr, fun v => (e v).symm⟩

private lemma cut {a p b l d r : ℕ} (hr : r < 2^d)
    (h : Join (run d (a+3^p*r)) (p + ones d (a+3^p*r))
      (run d (b+3^l*r)) (l + ones d (b+3^l*r))) : Join a p b l := by
  obtain ⟨j, u, hu, e⟩ := h
  refine ⟨d+j, r+2^d*u, Block.join_lt hr hu, fun v => ?_⟩
  rw [pow_add, show r+2^d*u+2^d*2^j*v = r+2^d*(u+2^j*v) by ring,
    run_add, run_add d j, restrict_form a p d, restrict_form b l d]
  exact e v

private lemma equal_move (c : ℕ) (hc : 0 < c) :
    ∃ d t, t < 2^d ∧ ∀ x : ℕ, x%2^d = t →
      ones d x = ones d (x+c) ∧ ∃ e < c, run d (x+c) = run d x + e := by
  by_cases h : c = 1
  · subst c
    refine ⟨3, 4, by decide, fun x hx => ?_⟩
    change x%8 = 4 at hx
    have he : x ≡ 4 [MOD 2^3] := hx
    refine ⟨(ones_mod he).trans ((show ones 3 4 = ones 3 5 by decide).trans
      (ones_mod (he.add_right 1)).symm), 0, by decide, ?_⟩
    change step 1 (step 1 (step 1 (x+1))) = step 1 (step 1 (step 1 x))
    unfold step; split_ifs <;> omega
  by_cases h2 : c%2 = 0
  · refine ⟨1, 0, by decide, fun x hx => ?_⟩
    change x%2 = 0 at hx
    refine ⟨by simp [ones, hx, Nat.add_mod, h2], c/2, by omega, ?_⟩
    simp only [run_one, step]; split_ifs <;> omega
  by_cases h4 : c%4 = 1
  · refine ⟨2, 1, by decide, fun x hx => ?_⟩
    change x%4 = 1 at hx
    have e1 : x ≡ 1 [MOD 2^2] := hx
    have e2 : x+c ≡ 2 [MOD 2^2] := by change (x+c)%4 = 2; omega
    refine ⟨(ones_mod e1).trans ((show ones 2 1 = ones 2 2 by decide).trans
      (ones_mod e2).symm), (3*c+1)/4, by omega, ?_⟩
    change step 1 (step 1 (x+c)) = step 1 (step 1 x) + _
    unfold step; split_ifs <;> omega
  · refine ⟨2, 2, by decide, fun x hx => ?_⟩
    change x%4 = 2 at hx
    have e1 : x ≡ 2 [MOD 2^2] := hx
    have e2 : x+c ≡ 1 [MOD 2^2] := by change (x+c)%4 = 1; omega
    refine ⟨(ones_mod e1).trans ((show ones 2 2 = ones 2 1 by decide).trans
      (ones_mod e2).symm), (3*c-1)/4, by omega, ?_⟩
    change step 1 (step 1 (x+c)) = step 1 (step 1 x) + _
    unfold step; split_ifs <;> omega

private lemma equal_slopes (a p c : ℕ) : Join a p (a+c) p := by
  induction c using Nat.strong_induction_on generalizing a p with
  | ind c ih =>
    by_cases z : c = 0
    · subst c; exact ⟨0, 0, by decide, fun _ => rfl⟩
    obtain ⟨d, t, ht, move⟩ := equal_move c (by omega)
    obtain ⟨r, hr, e⟩ := prescribe a p d t ht
    obtain ⟨same, c', small, gap⟩ := move _ e
    apply cut hr
    rw [show a+c+3^p*r = (a+3^p*r)+c by omega, ← same, gap]
    exact ih c' small _ _

private lemma separated (h : ℕ) (prev : ∀ a p b, Join a p b (p+h))
    (a p b : ℕ) (hne : 3^(h+1)*a ≠ b) : Join a p b (p+(h+1)) := by
  let k := 3^(h+1)
  let gap (u v : ℕ) := (k*u-v) + (v-k*u)
  suffices ∀ m a b, gap a b = m → k*a ≠ b → Join a p b (p+(h+1)) from
    this _ a b rfl hne
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hm ne
    obtain ⟨r, hr, he⟩ := prescribe v (p+(h+1)) 1 0 (by decide)
    let x := u + 3^p*r
    let y := v + 3^(p+(h+1))*r
    have hy : y%2 = 0 := he
    have rel : k*x + v = k*u + y := by unfold x y k; rw [pow_add]; ring
    apply cut hr
    change Join (step 1 x) (p + (x%2+0)) (step 1 y) ((p+(h+1)) + (y%2+0))
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · simp only [hx, hy, add_zero, step, ite_true]
      have e : k*x = 2*(k*(x/2)) := by
        calc
          _ = k * (2*(x/2)) := by rw [show 2*(x/2) = x by omega]
          _ = _ := by ring
      have lt : gap (x/2) (y/2) < m := by unfold gap at hm ⊢; omega
      exact ih _ lt _ _ rfl (by omega)
    · rw [hx, hy, show p+(h+1)+(0+0) = p+(1+0)+h by omega]
      exact prev _ _ _

private lemma ordered_slopes (h a p b : ℕ) : Join a p b (p+h) := by
  induction h generalizing a p b with
  | zero =>
    rcases le_total a b with le | le
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
      exact equal_slopes a p c
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
      exact (equal_slopes b p c).symm
  | succ h ih =>
    by_cases ne : 3^(h+1)*a ≠ b
    · exact separated h ih a p b ne
    have eq := not_not.mp ne
    obtain ⟨r, hr, he⟩ := prescribe a p 1 1 (by decide)
    let x := a + 3^p*r
    let y := b + 3^(p+(h+1))*r
    let k := 3^(h+1)
    have hx : x%2 = 1 := he
    have ey : y = k*x := by unfold y k x; rw [← eq, pow_add]; ring
    have hy : y%2 = 1 := by rw [ey, Nat.mul_mod, hx, pow_three_odd]
    have hk : 1 < k := Nat.one_lt_pow (by omega) (by decide)
    apply cut hr
    change Join (step 1 x) (p + (x%2+0)) (step 1 y) ((p+(h+1)) + (y%2+0))
    rw [hx, hy, show p+(h+1)+(1+0) = p+(1+0)+(h+1) by omega]
    apply separated h ih
    change k * step 1 x ≠ step 1 y
    have ex : 2 * step 1 x = 3*x+1 := by rw [twice_step (by decide), hx]; simp
    have ev : 2 * step 1 y = 3*y+1 := by rw [twice_step (by decide), hy]; simp
    intro bad
    rw [ey] at ev bad
    linarith only [congrArg (k * ·) ex, congrArg (2 * ·) bad, ev, hk]

private lemma join_forms (a p b l : ℕ) : Join a p b l := by
  rcases le_total p l with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ordered_slopes k a p b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (ordered_slopes k b l a).symm

private def Common (F : Finset Block) (d r a p : ℕ) : Prop :=
  ∀ w ∈ F, ∀ v, run (w.len+d) (w.put (r+2^d*v)) = a + 3^p*v

private lemma Common.extend {F : Finset Block} {d r a p : ℕ} (h : Common F d r a p)
    (j u : ℕ) (w : Block) (hw : w ∈ F) (v : ℕ) :
    run (w.len+(d+j)) (w.put (r+2^d*u+2^(d+j)*v)) =
      run j (a+3^p*(u+2^j*v)) := by
  rw [← Nat.add_assoc, run_add, pow_add, show r+2^d*u+2^d*2^j*v = r+2^d*(u+2^j*v) by ring,
    h w hw]

private lemma merge_family (F : Finset Block) : ∃ d r a p, r < 2^d ∧ Common F d r a p := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, 0, by decide, by simp [Common]⟩
  | @insert w F _ ih =>
    obtain ⟨d, r, a, p, hr, old⟩ := ih
    let b := run w.len w.val
    let l := ones w.len w.val
    let b' := run d (b + 3^l*r)
    let l' := l + ones d (b + 3^l*r)
    have fresh : Common {w} d r b' l' := by
      intro z hz v
      rw [mem_singleton.mp hz, run_add, Block.put, run_lift, restrict_form]
    obtain ⟨j, u, hu, join⟩ := join_forms a p b' l'
    refine ⟨d+j, r+2^d*u, run j (a+3^p*u), p+ones j (a+3^p*u),
      Block.join_lt hr hu, ?_⟩
    intro z hz v
    rcases mem_insert.mp hz with rfl | h
    · rw [fresh.extend j u _ (mem_singleton_self _), ← join, restrict_form]
    · rw [old.extend j u _ h, restrict_form]

/-- Lemma 1 of the binary comparison argument. Even unequal suffix lengths
are allowed. The same `r,d,A,s` work for every suffix and every `v`. -/
theorem coalesce (F : Finset Block) :
    ∃ d r A s, r < 2^d ∧ 0 < s ∧ A%3 ≠ 0 ∧
      ∀ w ∈ F, ∀ v, run (w.len+d) (w.put (r+2^d*v)) = A+3^s*v := by
  obtain ⟨d, r, a, p, hr, h⟩ := merge_family F
  obtain ⟨u, hu, odd⟩ := prescribe a p 1 1 (by decide)
  let z := a+3^p*u
  have hz : z%2 = 1 := odd
  refine ⟨d+1, r+2^d*u, step 1 z, p+1, Block.join_lt hr hu, by omega, ?_, ?_⟩
  · have e := twice_step (by decide : 1%2 = 1) z
    rw [hz, pow_one, mul_one] at e
    omega
  · intro w hw v
    rw [h.extend 1 u w hw, restrict_form, run_one]
    change step 1 z + 3^(p+(z%2+0))*v = _
    rw [hz]

end Collatz
