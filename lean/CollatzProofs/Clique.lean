module

public import CollatzProofs.Extension

/-! An infinite directed clique for automatic covers of eligible paths,
and the consequence for finite unions of well-founded relations. -/

@[expose] public section
namespace Collatz
open Finset

def Covers (R : ℕ → ℕ → Prop) (B K : ℕ) : Prop :=
  ∀ x y, Eligible B K x y → R x y

private structure Stage (R : ℕ → ℕ → Prop) (p : ℕ) where
  earlier : Finset ℕ
  tail : Block
  unit : tail.put p % 3 ≠ 0
  accepted : ∀ x ∈ earlier, 0 < x ∧ x < 2^tail.len ∧ R x (tail.put p)

private lemma initial (R : ℕ → ℕ → Prop) (p : ℕ) : Nonempty (Stage R p) := by
  by_cases h : (2*p)%3 = 0
  · exact ⟨⟨∅, ⟨1, 1, by decide⟩, by simp only [Block.put, pow_one]; omega, by simp⟩⟩
  · exact ⟨⟨∅, ⟨1, 0, by decide⟩, by simpa [Block.put] using h, by simp⟩⟩

private lemma extend {σ : Type} [Finite σ] {M : Machine σ} {R : ℕ → ℕ → Prop}
    (recog : M.Recognizes R) {p : ℕ} (hp : 0 < p) (ret : Returns M.state p)
    {B K : ℕ} (cover : Covers R B K) (s : Stage R p) :
    ∃ (x : ℕ) (s' : Stage R p), s'.earlier = insert x s.earlier ∧ Good B x ∧
      ∀ a ∈ s.earlier, a < x ∧ R a x := by
  let C := max B (s.earlier.sup id)
  obtain ⟨x, w, keepx, keepy, unit, room, t, ht, he, path⟩ :=
    M.extend_pair hp ret s.tail s.unit C K
  have bc : B ≤ C := le_max_left _ _
  have cx : C < x := (path 0 (by omega)).1
  have big (a : ℕ) (ha : a ∈ s.earlier) : a < x :=
    lt_of_le_of_lt ((Finset.le_sup (f := id) ha).trans (le_max_right _ _)) cx
  have copy (a : ℕ) (ha : a ∈ s.earlier) (y : ℕ) (hy : M.Keeps p s.tail y) : R a y := by
    obtain ⟨v, hv, eq, rfl⟩ := hy
    obtain ⟨pos, lt, rel⟩ := s.accepted _ ha
    exact M.substitute recog hp hv pos lt eq rel
  have edge : R x (w.put p) :=
    cover _ _ ⟨t, ht, he, fun i hi => ⟨bc.trans_lt (path i hi).1, (path i hi).2⟩⟩
  have ok : ∀ a ∈ insert x s.earlier, 0 < a ∧ a < 2^w.len ∧ R a (w.put p) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨(Nat.zero_le _).trans_lt cx, room, edge⟩
    · exact ⟨(s.accepted _ ha).1, (big a ha).trans room, copy _ ha _ keepy⟩
  exact ⟨x, ⟨_, w, unit, ok⟩, rfl, ⟨bc.trans_lt cx, (path 0 (by omega)).2⟩,
    fun a ha => ⟨big a ha, copy _ ha _ keepx⟩⟩

/-- This is a clique of comparisons, not an infinite Collatz trajectory. -/
theorem directed_clique {R : ℕ → ℕ → Prop} (auto : BinaryAutomatic R)
    {B K : ℕ} (cover : Covers R B K) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, Good B (x i)) ∧ ∀ i j, i < j → R (x i) (x j) := by
  obtain ⟨σ, fin, M, recog⟩ := auto
  let _ : Finite σ := fin
  obtain ⟨p, hp, ret⟩ := terminal_prefix M.state
  obtain ⟨s₀⟩ := initial R p
  choose pick next spec using extend recog hp ret cover
  let st (i : ℕ) := next^[i] s₀
  let x (i : ℕ) := pick (st i)
  have upd (i : ℕ) : (st (i+1)).earlier = insert (x i) (st i).earlier := by
    unfold st x
    rw [Function.iterate_succ_apply']
    exact (spec _).1
  have mem (i j : ℕ) (lt : i < j) : x i ∈ (st j).earlier := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [upd]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
      · exact mem_insert_of_mem (ih l)
      · exact mem_insert_self _ _
  have edge (i j : ℕ) (lt : i < j) : x i < x j ∧ R (x i) (x j) :=
    (spec (st j)).2.2 _ (mem i j lt)
  exact ⟨x, fun i j h => (edge i j h).1, fun i => (spec _).2.1, fun i j h => (edge i j h).2⟩

/-- Pick a minimal value in each remaining infinite tail. No directed
edge of this color goes from an earlier to a later selected element. -/
private lemma thin (x : ℕ → ℕ) (S : ℕ → ℕ → Prop)
    (wf : WellFounded (fun y x => S x y)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i < j → ¬S (x (g i)) (x (g j)) := by
  have pick (n : ℕ) : ∃ m ≥ n, ∀ l ≥ n, ¬S (x m) (x l) := by
    obtain ⟨a, ⟨m, hm, rfl⟩, min⟩ := wf.has_min {a | ∃ m ≥ n, x m = a}
      ⟨x n, n, le_rfl, rfl⟩
    exact ⟨m, hm, fun l hl => min _ ⟨l, hl, rfl⟩⟩
  choose f hf hmin using pick
  let next (a : ℕ) := f a + 1
  let u (i : ℕ) := next^[i] 0
  let g (i : ℕ) := f (u i)
  have e (i : ℕ) : u (i+1) = g i+1 := Function.iterate_succ_apply' next i 0
  have inc : StrictMono g := strictMono_nat_of_lt_succ fun i => by
    have h : u (i+1) ≤ g (i+1) := hf _
    rwa [e] at h
  exact ⟨g, inc, fun i j h => hmin (u i) (g j) ((hf _).trans (inc h).le)⟩

private lemma no_cover_seq {ι : Type} (S : ι → ℕ → ℕ → Prop)
    (wf : ∀ c, WellFounded (fun y x => S c x y)) (F : Finset ι)
    (x : ℕ → ℕ) (edges : ∀ i j, i < j → ∃ c ∈ F, S c (x i) (x j)) : False := by
  classical
  induction F using Finset.induction_on generalizing x with
  | empty => simpa using edges 0 1 (by decide)
  | @insert c F _ ih =>
    obtain ⟨g, inc, free⟩ := thin x (S c) (wf c)
    apply ih (x ∘ g)
    intro i j lt
    obtain ⟨a, ha, e⟩ := edges _ _ (inc lt)
    rcases mem_insert.mp ha with rfl | ha
    · exact (free i j lt e).elim
    · exact ⟨a, ha, e⟩

/-- Only the covering relation must be automatic. The individual
well-founded relations can be arbitrary and need not be transitive. -/
theorem no_finite_wf_cover {R : ℕ → ℕ → Prop} (auto : BinaryAutomatic R)
    {B K : ℕ} (cover : Covers R B K) {ι : Type} [Finite ι] (S : ι → ℕ → ℕ → Prop)
    (wf : ∀ c, WellFounded (fun y x => S c x y)) :
    ¬ (∀ x y, R x y → ∃ c, S c x y) := by
  intro h
  let _ := Fintype.ofFinite ι
  obtain ⟨x, _, _, edges⟩ := directed_clique auto cover
  apply no_cover_seq S wf univ x
  intro i j lt
  obtain ⟨c, hc⟩ := h _ _ (edges i j lt)
  exact ⟨c, mem_univ _, hc⟩

end Collatz
