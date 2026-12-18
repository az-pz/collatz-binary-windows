module

public import CollatzProofs.Residues

/-! One extension of a directed clique. The leading word `p` never has
to change. The free space in the tail of `y` accommodates the new `x`. -/

@[expose] public section
namespace Collatz

private lemma clique_scales {p : ℕ} (hp : 0 < p) (d e s K J : ℕ) :
    ∃ k ≥ K, ∃ n ≥ width p + J,
      p*3^(s+k) < 2^(d+k+e+n)*p ∧ 2^(d+k+e+n)*p < (p+1)*3^(s+k) := by
  obtain ⟨a, ha, large⟩ := large_factor (2^(d+e+(width p+J))) K
  obtain ⟨j, l, _, lower, upper⟩ := leading_scales hp hp (s+a)
  let k := a+j
  rw [add_assoc s a j] at lower upper
  have big : 2^(d+k+e+(width p+J)) < 3^(s+k) := by
    calc
      _ = 2^(d+e+(width p+J))*2^a*2^j := by rw [← pow_add, ← pow_add]; congr 1; unfold k; omega
      _ < 3^a*2^j := Nat.mul_lt_mul_of_pos_right large (by positivity)
      _ ≤ 3^a*3^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have lgt : 3^(s+k) < 2^l := Nat.lt_of_mul_lt_mul_right (a := p) (by
    rw [mul_comm _ p]; exact lower)
  have sz := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (big.trans lgt)
  refine ⟨k, ha.trans (Nat.le_add_right _ _), l-(d+k+e), by omega, ?_⟩
  rw [Nat.add_sub_of_le (show d+k+e ≤ l by omega)]
  exact ⟨lower, upper⟩

private lemma room_for_suffix {u p t n J : ℕ} (hu : u < (p+1)*2^t)
    (hn : width p + J ≤ n) (w : Block) (hw : w.len ≤ J) :
    w.put u < 2^(n+t) := by
  have e : u < 2^(width p+t) := by
    rw [pow_add]
    exact hu.trans_le (Nat.mul_le_mul_right _ (below_width p))
  exact (Block.join_lt w.valid e).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private lemma fit_window {p d k e n s J : ℕ} (hp : 0 < p) (hn : width p + J ≤ n)
    (lo : p*3^(s+k) < 2^(d+k+e+n)*p) (hi : 2^(d+k+e+n)*p < (p+1)*3^(s+k))
    (A r : ℕ) :
    ∃ pad, ∀ z : Block, let y := z.put (p*2^pad)
      2^k * (2^e*y+1) ≡ 3^k * (A+1) [MOD 3^(s+k)] →
      ∃ (v : ℕ) (next : Block), y = next.put p ∧ Begins p (r+2^d*v) ∧
        run k (A+3^s*v) = 2^e*y ∧
        ∀ w : Block, w.len ≤ J → w.put (r+2^d*v) < 2^next.len := by
  let a := 3^(s+k)
  let b := 3^k*(A+1)
  let c := 2^d*b
  let g := a*r+2^d*2^k
  let L := max b (max c (g+2^(d+k+e)))
  have hb : b < 2^L := (le_max_left _ _).trans_lt (Nat.lt_two_pow_self (n := L))
  have hc : c < 2^L := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt
    (Nat.lt_two_pow_self (n := L))
  have hg : g+2^(d+k+e) < 2^L := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
    (Nat.lt_two_pow_self (n := L))
  refine ⟨n+L, fun z => ?_⟩
  intro y h
  have ly : b ≤ y := calc
    b ≤ 2^L := hb.le
    _ ≤ 2^(n+L) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    _ ≤ p*2^(n+L) := Nat.le_mul_of_pos_left _ hp
    _ ≤ _ := z.put_le _
  have le : b ≤ 2^k*(2^e*y+1) := calc
    _ ≤ 2^e*y := ly.trans (Nat.le_mul_of_pos_left _ (by positivity))
    _ ≤ 2^e*y+1 := Nat.le_succ _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd' le).mp h.symm
  have eq : a*v + b = 2^k*(2^e*y+1) := by rw [← hv, Nat.sub_add_cancel le]
  let t := L + z.len
  have err : g+2^(d+k+e)*z.val < 2^t := calc
    _ ≤ g*2^z.len+2^(d+k+e)*2^z.len := Nat.add_le_add
      (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ z.valid.le)
    _ = (g+2^(d+k+e))*2^z.len := (add_mul _ _ _).symm
    _ < _ := by
      unfold t
      rw [pow_add 2 L z.len]
      exact Nat.mul_lt_mul_of_pos_right hg (by positivity)
  have eq' : a*(r+2^d*v)+c = 2^t*(2^(d+k+e+n)*p)+(g+2^(d+k+e)*z.val) := by
    have eqd := congrArg (2^d * ·) eq
    unfold y Block.put at eqd
    unfold c g t
    simp only [pow_add] at eqd ⊢
    linarith only [eqd]
  have fit := approximate_window lo hi eq'
    (hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) err
  obtain ⟨w, _, hw⟩ := split_word fit.1 fit.2
  let zeros : Block := ⟨n+L, 0, by positivity⟩
  refine ⟨v, zeros.cat z, ?_, ⟨w, hw⟩, reverse_rise ?_, ?_⟩
  · rw [Block.cat_put]
    simp [y, zeros, Block.put, mul_comm]
  · unfold a b at eq
    rw [pow_add] at eq
    linarith only [eq]
  · intro u hu
    have he : (zeros.cat z).len = n + t := by change z.len+(n+L) = n+(L+z.len); omega
    rw [he]
    exact room_for_suffix fit.2 hn u hu

namespace Machine
variable {σ : Type} [Finite σ] (M : Machine σ)

/-- Both numbers preserve all earlier comparisons, but only one directed
edge (`x` to `next.put p`) comes from this newly constructed trajectory. -/
theorem extend_pair {p : ℕ} (hp : 0 < p) (ret : Returns M.state p) (w : Block)
    (unit : w.put p % 3 ≠ 0) (B K : ℕ) :
    ∃ (x : ℕ) (next : Block), M.Keeps p w x ∧ M.Keeps p w (next.put p) ∧
      next.put p % 3 ≠ 0 ∧ x < 2^next.len ∧ Eligible B K x (next.put p) := by
  obtain ⟨F, reaches⟩ := M.return_family hp ret w
  obtain ⟨d, r, A, s, _, _, _, common⟩ := coalesce F
  let J := F.sup Block.len
  obtain ⟨D, hd, shift⟩ := M.loop_shifts hp ret w
  obtain ⟨e, route⟩ := route_residue (show 0 < 3*D by positivity) unit
  obtain ⟨k, hk, n, hn, lo, hi⟩ := clique_scales hp d e s (max (3*D) K) J
  obtain ⟨i, target⟩ := route k ((le_max_left _ _).trans hk) s A
  obtain ⟨g, hg, jump⟩ := shift (s+k) (3*i)
  obtain ⟨pad, fits⟩ := fit_window hp hn lo hi A r
  obtain ⟨z, t, f, kept, res, big, fast⟩ :=
    M.controlled hp ret w g hg (s+k) pad (3*(J+d+k+e)+B)
  let y := z.put (p*2^pad)
  have value : y ≡ w.put p + 3*D*i [MOD 3^(s+k)] := by
    rw [show 3*D*i = D*(3*i) by ring]
    exact res.trans jump
  have unit' : y%3 ≠ 0 := by
    have hk' : 0 < k := lt_of_lt_of_le (by positivity : 0 < 3*D) ((le_max_left _ _).trans hk)
    have ey : y%3 = (w.put p + 3*D*i)%3 := value.of_dvd (dvd_pow_self 3 (by omega))
    rwa [ey, mul_assoc 3 D i, Nat.add_mul_mod_self_left]
  have align : 2^k*(2^e*y+1) ≡ 3^k*(A+1) [MOD 3^(s+k)] :=
    (((value.mul_left (2^e)).add_right 1).mul_left (2^k)).trans target
  obtain ⟨v, next, ey, pre, rise, room⟩ := fits z align
  obtain ⟨a, ha, keepx⟩ := reaches _ pre
  let x := a.put (r+2^d*v)
  let L := a.len+d+k+e
  have hJ : a.len ≤ J := Finset.le_sup ha
  have path : run L x = y := by
    unfold L x
    rw [run_add, run_add (a.len+d) k, common a ha, rise, run_halves]
  change y = next.put p at ey
  refine ⟨x, next, keepx, ey ▸ kept, ey ▸ unit', room a hJ, L, ?_, path.trans ey, ?_⟩
  · unfold L; omega
  · have hit : run (L+t) x = 2^f * 1 := by rw [run_add, path, mul_one]; exact fast
    have size : 3*(L+t)+0+B ≤ f := by unfold L; omega
    intro j hj
    exact prefix_good (by decide) hit (show run 0 1 = 1 by rfl) size j (by omega)

end Machine
end Collatz
