module

public import CollatzProofs.Choices

/-! Finite windows record the input and the shortcut state together.
The suffix after `i` positions is read by division on the first track
and by `run i` on the second. -/

@[expose] public section
noncomputable section
namespace Collatz.Digits
open Finset Real

abbrev Pair := ℕ × ℕ
def box (q : ℕ) := range (2^q) ×ˢ range (2^q)
def cut (q : ℕ) (w : Pair) : Pair := (w.1 % 2^q, w.2 % 2^q)
def advance (i : ℕ) (w : Pair) : Pair := (w.1 / 2^i, run i w.2)
def cell (q : ℕ) (w : Pair) (i : ℕ) := cut q (advance i w)

lemma mem_box {w : Pair} {q : ℕ} : w ∈ box q ↔ w.1 < 2^q ∧ w.2 < 2^q := by simp [box]

lemma cut_mem (q : ℕ) (w : Pair) : cut q w ∈ box q :=
  mem_box.mpr ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩

@[simp] lemma card_box (q : ℕ) : (box q).card = 2^q * 2^q := by simp [box]

lemma cut_of_mem {q : ℕ} {w : Pair} (h : w ∈ box q) : cut q w = w :=
  Prod.ext (Nat.mod_eq_of_lt (mem_box.mp h).1) (Nat.mod_eq_of_lt (mem_box.mp h).2)

lemma advance_add (i j : ℕ) (w : Pair) :
    advance (i+j) w = advance j (advance i w) := by
  simp [advance, pow_add, run_add, Nat.div_div_eq_div_mul]

lemma run_mod {x y i k q : ℕ} (h : x ≡ y [MOD 2^q]) (le : i+k ≤ q) :
    run i x ≡ run i y [MOD 2^k] := by
  apply parities_mod.mp
  intro j hj
  rw [← run_add, ← run_add]
  exact parities_mod.mpr h _ (by omega)

lemma div_mod {x y i k q : ℕ} (h : x ≡ y [MOD 2^q]) (le : i+k ≤ q) :
    x/2^i ≡ y/2^i [MOD 2^k] := by
  have e : x%2^(i+k) = y%2^(i+k) := h.of_dvd (pow_dvd_pow _ le)
  change x/2^i%2^k = y/2^i%2^k
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, ← pow_add, e]

lemma cell_mod {u v : Pair} {q i k : ℕ} (h : cut q u = cut q v) (le : i+k ≤ q) :
    cell k u i = cell k v i :=
  Prod.ext (div_mod (show u.1 ≡ v.1 [MOD 2^q] from congrArg Prod.fst h) le)
    (run_mod (show u.2 ≡ v.2 [MOD 2^q] from congrArg Prod.snd h) le)

lemma cell_cut {q i k : ℕ} (w : Pair) (le : i+k ≤ q) :
    cell k (cut q w) i = cell k w i :=
  cell_mod (cut_of_mem (cut_mem q w)) le

private lemma reindex {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (g : α → β) (f : β → ℝ) (card : s.card = t.card)
    (maps : Set.MapsTo g s t) (inj : Set.InjOn g s) :
    ∑ i ∈ s, f (g i) = ∑ j ∈ t, f j := by
  have sub : s.image g ⊆ t := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact maps hi
  have e := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj, card])
  rw [← sum_image inj, e]

private lemma run_recover {x y m n : ℕ} (hx : x < 2^(m+n)) (hy : y < 2^(m+n))
    (l : x ≡ y [MOD 2^m]) (r : run m x ≡ run m y [MOD 2^n]) : x = y := by
  refine Nat.ModEq.eq_of_lt_of_lt (parities_mod.mp ?_) hx hy
  intro i hi
  rcases lt_or_ge i m with lt | le
  · exact parities_mod.mpr l i lt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [run_add, run_add]
    exact parities_mod.mpr r j (by omega)

private lemma sum_run_split (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ y ∈ range (2^(m+n)), f (y%2^m) (run m y % 2^n) =
      ∑ u ∈ range (2^m), ∑ v ∈ range (2^n), f u v := by
  let g (y : ℕ) := (y%2^m, run m y % 2^n)
  have he := reindex (range (2^(m+n))) (range (2^m) ×ˢ range (2^n)) g
    (fun w => f w.1 w.2) (by simp [pow_add]) (by
      intro y _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        mem_range.mpr (Nat.mod_lt _ (by positivity))⟩) (by
      intro x hx y hy h
      exact run_recover (mem_range.mp hx) (mem_range.mp hy) (congrArg Prod.fst h) (congrArg Prod.snd h))
  rw [sum_product] at he
  exact he

lemma sum_box_split (m n : ℕ) (f : Pair → Pair → ℝ) :
    ∑ w ∈ box (m+n), f (cut m w) (cell n w m) =
      ∑ u ∈ box m, ∑ v ∈ box n, f u v := by
  let g (w : Pair) := (cut m w, cell n w m)
  have he := reindex (box (m+n)) (box m ×ˢ box n) g (fun z => f z.1 z.2)
    (by rw [card_product, card_box, card_box, card_box, pow_add]; ring)
    (by intro w _; exact mem_product.mpr ⟨cut_mem _ _, cut_mem _ _⟩) (by
      intro x hx y hy h
      have l : cut m x = cut m y := congrArg Prod.fst h
      have r : cell n x m = cell n y m := congrArg Prod.snd h
      obtain ⟨x1, x2⟩ := mem_box.mp hx
      obtain ⟨y1, y2⟩ := mem_box.mp hy
      refine Prod.ext ?_ (run_recover x2 y2 (congrArg Prod.snd l) (congrArg Prod.snd r))
      have low : x.1%2^m = y.1%2^m := congrArg Prod.fst l
      have high : x.1/2^m%2^n = y.1/2^m%2^n := congrArg Prod.fst r
      rw [pow_add] at x1 y1
      rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul x1), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul y1)] at high
      have e := Nat.mod_add_div x.1 (2^m)
      rw [low, high, Nat.mod_add_div] at e
      exact e.symm)
  rw [sum_product] at he
  exact he

structure Test (k : ℕ) where
  value : Pair → ℝ
  bound : ∀ w, |value w| ≤ 1
  center : ∀ u, ∑ y ∈ range (2^k), value (u,y) = 0

structure Signal (q : ℕ) where
  weight : Pair → ℝ
  pos : ∀ w, 0 < weight w
  total : ∀ u, ∑ y ∈ range (2^q), weight (u,y) ≤ (2:ℝ)^q

namespace Test
variable {k : ℕ} (T : Test k)

def score (w : Pair) (i : ℕ) := T.value (cell k w i)
def interior (q : ℕ) (w : Pair) := ∑ i ∈ range (q-k), T.score w i

private lemma centered_sum (u j q : ℕ) (le : j+k ≤ q)
    (G : ℕ → ℝ) (localG : ∀ x, G (x%2^j) = G x) :
    ∑ x ∈ range (2^q), T.value (u, run j x % 2^k) * G x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_assoc]
  let f (l r : ℕ) := T.value (u,r%2^k) * G l
  calc
    _ = ∑ x ∈ range (2^(j+(k+n))), f (x%2^j) (run j x%2^(k+n)) := by
      apply sum_congr rfl
      intro x _
      unfold f
      rw [localG, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
    _ = _ := by
      rw [sum_run_split]
      apply sum_eq_zero
      intro l _
      have e := sum_run_split k n (fun y _ => T.value (u,y) * G l)
      simpa only [f, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul,
        T.center, zero_mul, mul_zero] using e

private lemma fair (q u : ℕ) (t : ℝ) :
    Fair (range (2^q)) k (q-k) t (fun y => T.score (u,y)) := by
  intro j hj I sep
  apply T.centered_sum (u/2^j%2^k) j q (by omega)
  intro x
  apply prod_congr rfl
  intro i hi
  have e : run i (x%2^j)%2^k = run i x%2^k := run_mod (Nat.mod_modEq _ _) (sep i hi)
  simp only [score, cell, cut, advance, e]

def predictor (hk : 0 < k) (q : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) : Signal q where
  weight := bet k (q-k) t T.score
  pos w := (bet_gain hk ht ht' w (fun _ _ => T.bound _)).1
  total u := by
    have e := bet_fair hk (T.fair q u t)
    rw [card_range, Nat.cast_pow, Nat.cast_ofNat] at e
    exact e.le

lemma predictor_gain (hk : 0 < k) (q : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (w : Pair) :
    t * T.interior q w - q * (2*t^2) ≤ k * log ((T.predictor hk q ht ht').weight w) := by
  have h := (bet_gain (N := q-k) (f := T.score) hk ht ht' w (fun _ _ => T.bound _)).2
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le q k)) (by positivity)) _) h

end Test

namespace Source
variable {B L : ℕ} (s : Source B L)

def pair (z : Choices B) : Pair := (s.input z, s.start z)
def record (q : ℕ) (z : Choices B) (j : ℕ) := cell q (s.pair z) (j*L)
def mult (q : ℕ) (z : Choices B) (j : ℕ) := multiplier s.D (s.start z) (j*L) % 2^q

lemma record_local {a j : ℕ} {z z' : Choices B} (h : Same (j+a) z z') :
    s.record (a*L) z j = s.record (a*L) z' j :=
  cell_mod (q := (j+a)*L) (Prod.ext (s.input_mod h) (s.start_mod h)) (by rw [add_mul])

lemma mult_local (q : ℕ) {j : ℕ} {z z' : Choices B} (h : Same j z z') :
    s.mult q z j = s.mult q z' j := by
  unfold mult multiplier
  rw [ones_mod (s.start_mod h)]

lemma mult_flip (q : ℕ) (z : Choices B) (j : ℕ) : s.mult q (flip z j) j = s.mult q z j :=
  s.mult_local _ (same_flip _ le_rfl)

end Source
end Collatz.Digits
