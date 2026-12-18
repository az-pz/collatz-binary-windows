module

public import CollatzProofs.Comparator

/-! Control of a ternary residue while preserving a binary automaton state.
An equal-length pair of loops gives a translation: take the inverse of
the first loop on the finite residue orbit, then append the second. -/

@[expose] public section
namespace Collatz

private lemma solve_affine {m C a b : ℕ} (hm : 0 < m)
    (ha : C.gcd m ∣ a) (hb : C.gcd m ∣ b) :
    ∃ t : ℕ, a + C*t ≡ b [MOD m] := by
  let g := C.gcd m
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have mp : 0 < m/g := Nat.div_pos (Nat.gcd_le_right _ hm) gp
  let f : Fin (m/g) → Fin (m/g) := fun i =>
    ⟨(a/g + C/g*i.val) % (m/g), Nat.mod_lt _ mp⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : a/g + C/g*i.val ≡ a/g + C/g*j.val [MOD m/g] := congrArg Fin.val h
    have cop : (m/g).Coprime (C/g) := (Nat.coprime_div_gcd_div_gcd gp).symm
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel' _ eq)).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨(b/g)%(m/g), Nat.mod_lt _ mp⟩
  have e : a/g + C/g*i.val ≡ b/g [MOD m/g] := congrArg Fin.val hi
  have he := e.mul_left' g
  rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left C m), Nat.mul_div_cancel' (Nat.gcd_dvd_right C m)] at he
  exact ⟨_, he⟩

lemma route_residue {D y : ℕ} (hd : 0 < D) (unit : y%3 ≠ 0) :
    ∃ e : ℕ, ∀ k ≥ D, ∀ s A : ℕ, ∃ i : ℕ,
      2^k * (2^e * (y+D*i) + 1) ≡ 3^k * (A+1) [MOD 3^(s+k)] := by
  obtain ⟨e, _, he⟩ := target_power unit (by decide : 1%3 ≠ 0) D 1
  refine ⟨e, fun k hk s A => ?_⟩
  have cg : (2^(k+e)*D).gcd (3^(s+k)) ∣ 3^D := by
    have cop : Nat.Coprime (2^(k+e)) (3^(s+k)) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    rw [cop.gcd_mul_left_cancel]
    obtain ⟨i, _, ei⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Nat.gcd_dvd_right D (3^(s+k)))
    have l := Nat.gcd_le_left (3^(s+k)) hd
    rw [ei] at l ⊢
    exact pow_dvd_pow _ (le_trans (Nat.lt_pow_self (by decide : 1 < 3)).le l)
  have a := cg.trans (dvd_mul_of_dvd_right he (2^k))
  have b := cg.trans (dvd_mul_of_dvd_left (pow_dvd_pow 3 hk) (A+1))
  obtain ⟨i, h⟩ := solve_affine (by positivity) a b
  refine ⟨i, ?_⟩
  rwa [show 2^k*(2^e*(y+D*i)+1) = 2^k*(2^e*y+1) + 2^(k+e)*D*i by rw [pow_add]; ring]

namespace Block

lemma residue (w : Block) {u v m : ℕ} (h : u ≡ v [MOD m]) :
    w.put u ≡ w.put v [MOD m] := (h.mul_left _).add_left _

private lemma cancel (w : Block) {u v R : ℕ} (h : w.put u ≡ w.put v [MOD 3^R]) :
    u ≡ v [MOD 3^R] := by
  have hc : Nat.Coprime (3^R) (2^w.len) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' w.val h)

private lemma predecessor (w : Block) (p R : ℕ) :
    ∃ n : ℕ, w.put (w.put^[n] p) ≡ p [MOD 3^R] := by
  let f (i : ℕ) : Fin (3^R) := ⟨w.put^[i] p % 3^R, Nat.mod_lt _ (by positivity)⟩
  obtain ⟨i, j, lt, he⟩ : ∃ i j, i < j ∧ f j = f i := by
    obtain ⟨i, j, hn, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hn with l | l
    · exact ⟨i, j, l, e.symm⟩
    · exact ⟨j, i, l, e⟩
  have cancelN (i u v : ℕ) (e : w.put^[i] u ≡ w.put^[i] v [MOD 3^R]) :
      u ≡ v [MOD 3^R] := by
    induction i with
    | zero => exact e
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
      exact ih (w.cancel e)
  have e : w.put^[j] p ≡ w.put^[i] p [MOD 3^R] := congrArg Fin.val he
  let n := j-i-1
  rw [show j = i+(n+1) by unfold n; omega, Function.iterate_add_apply,
    Function.iterate_succ_apply'] at e
  exact ⟨n, cancelN i _ _ e⟩

end Block

namespace Machine
variable {σ : Type} (M : Machine σ)

private lemma invert_loop {p : ℕ} (hp : 0 < p) (w : Block)
    (hw : M.state (w.put p) = M.state p) (R : ℕ) :
    ∃ v : Block, M.state (v.put p) = M.state p ∧
      w.put (v.put p) ≡ p [MOD 3^R] ∧ v.put (w.put p) = w.put (v.put p) := by
  obtain ⟨n, e⟩ := w.predecessor p R
  have rep (j : ℕ) : ∃ v : Block, (∀ u, v.put u = w.put^[j] u) ∧
      M.state (v.put p) = M.state p := by
    induction j with
    | zero => exact ⟨Block.empty, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨v, hv, eq⟩ := ih
      refine ⟨v.cat w, fun u => ?_, ?_⟩
      · rw [Block.cat_put, hv, Function.iterate_succ_apply']
      · rw [Block.cat_put, M.same_state (hp.trans_le (v.put_le p)) hp eq, hw]
  obtain ⟨v, hv, eq⟩ := rep n
  refine ⟨v, eq, by rwa [hv], ?_⟩
  rw [hv, hv, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private def joint (R u : ℕ) : σ × Fin (3^R) :=
  (M.state u, ⟨u%3^R, Nat.mod_lt _ (by positivity)⟩)

private lemma joint_returns [Finite σ] {p : ℕ} (hp : 0 < p) (ret : Returns M.state p)
    (R : ℕ) : ∃ F : Finset Block, ∀ u, Begins p u → ∃ w ∈ F,
      M.state (w.put u) = M.state p ∧ w.put u ≡ p [MOD 3^R] := by
  have h : Returns (M.joint R) p := by
    rintro u ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := ret (a.put p) ⟨a, rfl⟩
    have hloop : M.state ((a.cat b).put p) = M.state p := by rwa [Block.cat_put]
    obtain ⟨v, eq, he, comm⟩ := M.invert_loop hp (a.cat b) hloop R
    simp only [Block.cat_put] at comm he
    refine ⟨b.cat v, Prod.ext ?_ (Fin.ext ?_)⟩
    · change M.state ((b.cat v).put (a.put p)) = _
      rw [Block.cat_put, M.same_state ((hp.trans_le (a.put_le _)).trans_le (b.put_le _)) hp hb]
      exact eq
    · change ((b.cat v).put (a.put p))%3^R = p%3^R
      rw [Block.cat_put, comm]
      exact he
  have stable {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (e : M.joint R u = M.joint R v)
      (w : Block) : M.joint R (w.put u) = M.joint R (w.put v) :=
    Prod.ext (M.same_state hu hv (congrArg Prod.fst e) w)
      (Fin.ext (w.residue (show u ≡ v [MOD 3^R] from congrArg Fin.val (congrArg Prod.snd e))))
  obtain ⟨F, hF⟩ := finite_returns hp h stable
  refine ⟨F, fun u hu => ?_⟩
  obtain ⟨w, hw, e⟩ := hF u hu
  exact ⟨w, hw, congrArg Prod.fst e, congrArg Fin.val (congrArg Prod.snd e)⟩

private lemma two_loops [Finite σ] {p : ℕ} (hp : 0 < p) (ret : Returns M.state p) :
    ∃ a b : Block, M.state (a.put p) = M.state p ∧ M.state (b.put p) = M.state p ∧
      a.len = b.len ∧ a.val < b.val := by
  let _ := Fintype.ofFinite σ
  let n := Fintype.card σ
  let W (i : Fin (2^n)) : Block := ⟨n, i.val, i.isLt⟩
  let f (i : Fin (2^n)) := M.state ((W i).put p)
  obtain ⟨i, j, lt, e⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self)
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨i, j, l, eq⟩
    · exact ⟨j, i, l, eq.symm⟩
  obtain ⟨v, hv⟩ := ret ((W i).put p) ⟨W i, rfl⟩
  refine ⟨(W i).cat v, (W j).cat v, by rwa [Block.cat_put], ?_, rfl, ?_⟩
  · rw [Block.cat_put, M.same_state (hp.trans_le ((W j).put_le p))
      (hp.trans_le ((W i).put_le p)) e.symm]
    exact hv
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (show i.val < j.val from lt) (show 0 < 2^v.len by positivity)) v.val

lemma loop_shifts [Finite σ] {p : ℕ} (hp : 0 < p) (ret : Returns M.state p) (w : Block) :
    ∃ D > 0, ∀ R i : ℕ, ∃ g : Block, M.state (g.put p) = M.state p ∧
      w.put (g.put p) ≡ w.put p + D*i [MOD 3^R] := by
  obtain ⟨a, b, ha, hb, len, lt⟩ := M.two_loops hp ret
  let d := b.val-a.val
  have dp : 0 < d := Nat.sub_pos_of_lt lt
  refine ⟨2^w.len*d, by positivity, fun R i => ?_⟩
  have shift (j : ℕ) : ∃ u, Begins p u ∧ M.state u = M.state p ∧
      u ≡ p+d*j [MOD 3^R] := by
    induction j with
    | zero => exact ⟨p, ⟨Block.empty, by simp⟩, rfl, by simp [Nat.ModEq]⟩
    | succ j ih =>
      obtain ⟨u, pre, eq, res⟩ := ih
      have up := hp.trans_le pre.le
      have au := (M.same_state up hp eq a).trans (ha.trans eq.symm)
      obtain ⟨v, hv, hres, _⟩ := M.invert_loop up a au R
      have e (z : ℕ) : b.put z = a.put z + d := by unfold Block.put d; rw [len]; omega
      refine ⟨b.put (v.put u), (pre.extend v).extend b,
        (M.same_state (up.trans_le (v.put_le u)) hp (hv.trans eq) b).trans hb, ?_⟩
      rw [e, Nat.mul_succ, ← add_assoc]
      exact (hres.trans res).add_right d
  obtain ⟨u, ⟨g, rfl⟩, eq, h⟩ := shift i
  refine ⟨g, eq, ?_⟩
  rw [show w.put p + 2^w.len*d*i = w.put (p+d*i) by unfold Block.put; ring]
  exact w.residue h

def Keeps (p : ℕ) (w : Block) (y : ℕ) : Prop :=
  ∃ u, 0 < u ∧ M.state u = M.state p ∧ y = w.put u

lemma return_family [Finite σ] {p : ℕ} (hp : 0 < p) (ret : Returns M.state p) (w : Block) :
    ∃ F : Finset Block, ∀ u, Begins p u → ∃ z ∈ F, M.Keeps p w (z.put u) := by
  obtain ⟨F, all⟩ := finite_returns hp ret M.same_state
  refine ⟨F.image (fun v => v.cat w), fun u hu => ?_⟩
  obtain ⟨v, hv, eq⟩ := all u hu
  exact ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩, v.put u, (hp.trans_le hu.le).trans_le (v.put_le _),
    eq, Block.cat_put _ _ _⟩

theorem controlled [Finite σ] {p : ℕ} (hp : 0 < p) (ret : Returns M.state p)
    (w g : Block) (hg : M.state (g.put p) = M.state p) (R pad N : ℕ) :
    ∃ (z : Block) (t f : ℕ), let y := z.put (p*2^pad)
                            M.Keeps p w y ∧ y ≡ w.put (g.put p) [MOD 3^R] ∧
                            3*t+N ≤ f ∧ run t y = 2^f := by
  obtain ⟨F, hF⟩ := M.joint_returns hp ret R
  let W (v : Block) := (v.cat g).cat w
  obtain ⟨C, h⟩ := family_targets (F.image W)
    (show 0 < p*2^pad by positivity) (by decide : 1%3 ≠ 0)
  obtain ⟨u, f, big, pre, path⟩ := h (3*C+N)
  have ph : Begins p (p*2^pad) :=
    ⟨⟨pad, 0, by positivity⟩, by simp [Block.put, mul_comm]⟩
  have pu : Begins p u := by obtain ⟨b, rfl⟩ := pre; exact ph.extend b
  obtain ⟨v, hv, state, res⟩ := hF u pu
  obtain ⟨t, ht, hit⟩ := path (W v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  obtain ⟨z, ez⟩ := pre.extend (W v)
  refine ⟨z, t, f, ?_⟩
  dsimp only
  rw [← ez]
  have vp := (hp.trans_le pu.le).trans_le (v.put_le u)
  refine ⟨?_, ?_, by omega, by simpa only [mul_one] using hit⟩
  · exact ⟨g.put (v.put u), vp.trans_le (g.put_le _), (M.same_state vp hp state g).trans hg,
      by simp [W]⟩
  · simp only [W, Block.cat_put]
    exact w.residue (g.residue res)

end Machine
end Collatz
