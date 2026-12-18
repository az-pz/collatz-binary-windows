module

public import CollatzProofs.Paths

/-! Synchronous binary automata and the fixed-deadline comparison obstruction.
The proof uses a minimal element in the initial window and a run of halvings
at the far end. It needs no closure assumption about automatic relations. -/

@[expose] public section
namespace Collatz
open Finset

structure Machine (σ : Type) where
  start : σ
  move : σ → Fin 2 → Fin 2 → σ
  accept : σ → Prop

namespace Machine
variable {σ : Type} (M : Machine σ)

def bit (x : ℕ) : Fin 2 := ⟨x%2, Nat.mod_lt _ (by decide)⟩

/-- Read exactly `n` positions, most significant first, using leading zeros
as necessary. The recursive call consumes the more significant positions. -/
def read (q : σ) : ℕ → ℕ → ℕ → σ
  | 0, _, _ => q
  | n+1, x, y => M.move (read q n (x/2) (y/2)) (bit x) (bit y)

def final (x y : ℕ) := M.read M.start (width (max x y)) x y

def state (u : ℕ) := M.read M.start (width u) 0 u

def Recognizes (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x y, 0 < x → 0 < y → (R x y ↔ M.accept (M.final x y))

private lemma bit_add (x k : ℕ) : bit (x+2*k) = bit x :=
  Fin.ext (Nat.add_mul_mod_self_left _ _ _)

lemma read_append (q : σ) (n m x y a b : ℕ) (ha : a < 2^m) (hb : b < 2^m) :
    M.read q (n+m) (a+2^m*x) (b+2^m*y) = M.read (M.read q n x y) m a b := by
  induction m generalizing a b with
  | zero =>
    have ea : a = 0 := by simpa using ha
    have eb : b = 0 := by simpa using hb
    simp [ea, eb, read]
  | succ m ih =>
    have da : a/2 < 2^m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have db : b/2 < 2^m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    rw [← add_assoc]
    simp only [read]
    rw [pow_succ' 2 m, mul_assoc 2 _ x, mul_assoc 2 _ y, bit_add, bit_add,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide), ih _ _ da db]

lemma width_put {u : ℕ} (hu : 0 < u) (w : Block) : width (w.put u) = width u + w.len := by
  have lo : 2^(Nat.log 2 u + w.len) ≤ w.put u := by
    rw [pow_add, mul_comm, Block.put]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hu.ne')).trans (Nat.le_add_left _ _)
  have hi : w.put u < 2^(Nat.log 2 u + w.len + 1) := by
    rw [show Nat.log 2 u + w.len + 1 = w.len + width u by unfold width; omega]
    exact Block.join_lt w.valid (below_width u)
  unfold width
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi]
  omega

lemma padded {x u : ℕ} {w : Block} (hu : 0 < u) (hx : x < 2^w.len) :
    M.final x (w.put u) = M.read (M.state u) w.len x w.val := by
  have lt : x ≤ w.put u :=
    (hx.le.trans (Nat.le_mul_of_pos_right _ hu)).trans (Nat.le_add_left _ _)
  rw [final, max_eq_right lt, width_put hu, state]
  simpa only [mul_zero, add_zero, Block.put] using
    M.read_append M.start (width u) w.len 0 u x w.val hx w.valid

lemma state_put {u : ℕ} (hu : 0 < u) (w : Block) :
    M.state (w.put u) = M.read (M.state u) w.len 0 w.val := by
  simpa only [final, max_eq_right (Nat.zero_le _), state] using
    M.padded (w := w) (x := 0) hu (by positivity)

lemma same_state {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (eq : M.state u = M.state v)
    (w : Block) : M.state (w.put u) = M.state (w.put v) := by
  rw [M.state_put hu, M.state_put hv, eq]

lemma substitute {R : ℕ → ℕ → Prop} (recog : M.Recognizes R) {p u x : ℕ} {w : Block}
    (hp : 0 < p) (hu : 0 < u) (hx : 0 < x) (lt : x < 2^w.len)
    (eq : M.state u = M.state p) (h : R x (w.put p)) : R x (w.put u) := by
  rw [recog _ _ hx (hu.trans_le (w.put_le u)), M.padded hu lt, eq]
  rwa [recog _ _ hx (hp.trans_le (w.put_le p)), M.padded hp lt] at h

end Machine

def BinaryAutomatic (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (M : Machine σ), M.Recognizes R

def Returns {σ : Type} (f : ℕ → σ) (p : ℕ) : Prop :=
  ∀ u, Begins p u → ∃ v : Block, f (v.put u) = f p

lemma terminal_prefix {σ : Type} [Finite σ] (f : ℕ → σ) :
    ∃ p, 0 < p ∧ Returns f p := by
  classical
  let S (p : ℕ) := {q | ∃ u, Begins p u ∧ f u = q}
  have mem (p : ℕ) : f p ∈ S p := ⟨p, ⟨Block.empty, by simp⟩, rfl⟩
  have ex : ∃ n, ∃ p, 0 < p ∧ (S p).ncard = n := ⟨_, 1, by decide, rfl⟩
  obtain ⟨p, hp, e⟩ := Nat.find_spec ex
  refine ⟨p, hp, fun u hu => ?_⟩
  have sub : S u ⊆ S p := by
    rintro q ⟨z, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, hu.extend w, rfl⟩
  have hcard : (S p).ncard ≤ (S u).ncard :=
    e.trans_le (Nat.find_min' ex ⟨u, hp.trans_le hu.le, rfl⟩)
  have eq := Set.eq_of_subset_of_ncard_le sub hcard
  obtain ⟨z, ⟨w, rfl⟩, hz⟩ := (show f p ∈ S u by rw [eq]; exact mem p)
  exact ⟨w, hz⟩

lemma finite_returns {σ : Type} [Finite σ] {f : ℕ → σ} {p : ℕ}
    (hp : 0 < p) (h : Returns f p)
    (stable : ∀ {u v}, 0 < u → 0 < v → f u = f v → ∀ w : Block, f (w.put u) = f (w.put v)) :
    ∃ F : Finset Block, ∀ u, Begins p u → ∃ w ∈ F, f (w.put u) = f p := by
  classical
  let _ := Fintype.ofFinite σ
  have choice (q : σ) : ∃ w : Block, ∀ u, Begins p u → f u = q → f (w.put u) = f p := by
    by_cases e : ∃ v, Begins p v ∧ f v = q
    · obtain ⟨v, hv, rfl⟩ := e
      obtain ⟨w, hw⟩ := h v hv
      exact ⟨w, fun u hu eq => (stable (hp.trans_le hu.le) (hp.trans_le hv.le) eq w).trans hw⟩
    · exact ⟨Block.empty, fun u hu eq => (e ⟨u, hu, eq⟩).elim⟩
  choose W hW using choice
  exact ⟨univ.image W, fun u hu =>
    ⟨W (f u), mem_image.mpr ⟨f u, mem_univ _, rfl⟩, hW _ _ hu rfl⟩⟩

private lemma recycle {σ : Type} [Finite σ] {M : Machine σ} {R : ℕ → ℕ → Prop}
    (recog : M.Recognizes R) {p : ℕ} (hp : 0 < p) (ret : Returns M.state p)
    {w : Block} {x : ℕ} (hx : 0 < x) (lt : x < 2^w.len) (h : R x (w.put p))
    {b B : ℕ} (unit : b%3 ≠ 0) (good : Good B b) (K : ℕ) :
    ∃ z, R x z ∧ Eligible B K z b := by
  obtain ⟨F, use⟩ := finite_returns hp ret M.same_state
  obtain ⟨u, pre, all⟩ := family_paths (F.image (fun v => v.cat w)) hp unit good K
  obtain ⟨v, hv, eq⟩ := use u pre
  have path := all (v.cat w) (mem_image.mpr ⟨v, hv, rfl⟩)
  rw [Block.cat_put] at path
  exact ⟨_, M.substitute recog hp ((hp.trans_le pre.le).trans_le (v.put_le u)) hx lt eq h, path⟩

def Drops (R : ℕ → ℕ → Prop) (B K : ℕ) : Prop :=
  ∀ x, Good B x → ∃ j, 0 < j ∧ j ≤ K ∧ R x (run j x)

lemma path_window {R : ℕ → ℕ → Prop} {B K : ℕ}
    (tr : ∀ x y z, R x y → R y z → R x z) (drop : Drops R B K)
    {x y : ℕ} (path : Eligible B K x y) (i : ℕ) (hi : i < K) :
    ∃ j < K, R (run i x) (run j y) := by
  obtain ⟨t, ht, rfl, good⟩ := path
  suffices ∀ m a, t-a = m → a < t → ∃ j < K, R (run a x) (run j (run t x)) from
    this _ _ rfl (hi.trans_le ht)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a e lt
    obtain ⟨d, hd, dk, rel⟩ := drop _ (good a lt.le)
    rw [← run_add] at rel
    by_cases h : a+d < t
    · obtain ⟨j, hj, post⟩ := ih (t-(a+d)) (by omega) (a+d) rfl h
      exact ⟨j, hj, tr _ _ _ rel post⟩
    · refine ⟨a+d-t, by omega, ?_⟩
      rw [← run_add, Nat.add_sub_of_le (by omega)]
      exact rel

private lemma window_min {R : ℕ → ℕ → Prop} (tr : ∀ x y z, R x y → R y z → R x z)
    (irr : ∀ x, ¬R x x) (x : ℕ) {K : ℕ} (hk : 0 < K) :
    ∃ i < K, ∀ j < K, ¬R (run i x) (run j x) := by
  let r (i j : Fin K) := R (run j.val x) (run i.val x)
  let _ : IsTrans _ r := ⟨fun _ _ _ a b => tr _ _ _ b a⟩
  let _ : Std.Irrefl r := ⟨fun _ => irr _⟩
  obtain ⟨i, _, h⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨0, hk⟩, Set.mem_univ _⟩
  exact ⟨i.val, i.isLt, fun j hj => h ⟨j, hj⟩ (Set.mem_univ _)⟩

/-- A synchronized strict comparison fails at some fast input above any
cutoff, even if the waiting time is chosen adaptively up to `K`. -/
theorem no_bounded_comparator {R : ℕ → ℕ → Prop} (auto : BinaryAutomatic R)
    (tr : ∀ x y z, R x y → R y z → R x z) (irr : ∀ x, ¬R x x)
    (B K : ℕ) (hk : 0 < K) :
    ∃ x, Good B x ∧ ∀ j, 0 < j → j ≤ K → ¬R x (run j x) := by
  by_contra! hn
  have drop : Drops R B K := hn
  obtain ⟨σ, fin, M, recog⟩ := auto
  let _ : Finite σ := fin
  obtain ⟨p, hp, ret⟩ := terminal_prefix M.state
  obtain ⟨x, y, unit, rise, fits⟩ := rising_path hp B K
  obtain ⟨i, hi, minimal⟩ := window_min tr irr x hk
  obtain ⟨j, hj, rel⟩ := path_window tr drop rise i hi
  obtain ⟨w, ew, lt⟩ := fits i hi j hj
  rw [ew] at rel
  obtain ⟨t, ht, _, good⟩ := rise
  have gx : Good B x := good 0 (by omega)
  have pos : 0 < run i x := (Nat.zero_le B).trans_lt (good i (by omega)).1
  obtain ⟨z, accepted, path⟩ := recycle recog hp ret pos lt rel unit gx K
  obtain ⟨l, hl, back⟩ := path_window tr drop path 0 hk
  exact minimal l hl (tr _ z _ accepted back)

end Collatz
