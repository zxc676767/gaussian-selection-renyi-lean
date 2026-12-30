import Tail9Increasing

/-! A three-zero bound for the first variation in the bounded-score argument. -/
noncomputable section
open Real Set
open scoped ENat
namespace Selection

theorem tail9_select {S : Set ℝ} (h : 3 < S.encard) :
    ∃ u : Fin 4 → ℝ, StrictMono u ∧ ∀ i, u i ∈ S := by
  have hk : ((4 : ℕ) : ℕ∞) ≤ S.encard := by
    have h' := Order.add_one_le_of_lt h
    norm_num at h' ⊢
    exact h'
  obtain ⟨t,ht,hc⟩ := exists_subset_encard_eq hk
  have hf : t.Finite := (encard_le_coe_iff.mp hc.le).1
  rw [hf.encard_eq_coe_toFinset_card] at hc
  have he : hf.toFinset.card = 4 := by exact_mod_cast hc
  exact ⟨_,(hf.toFinset.orderEmbOfFin he).strictMono,
    fun i => ht (hf.mem_toFinset.mp (hf.toFinset.orderEmbOfFin_mem he i))⟩

theorem tail9_three_zero (a b c : ℝ) (hc : c ≤ 0) :
    {u : ℝ | 0 < u ∧ millsCoordinateR u + a + b*u + c*millsCoordinateQ u = 0}.encard ≤ 3 := by
  by_contra! h
  obtain ⟨u,hu,hz⟩ := tail9_select h
  let x := fun i => millsX (u i)
  have he i : millsL (x i) = u i := millsL_x (hz i).1
  have hx : StrictMono x := by
    intro i j hij
    apply millsL_strict.lt_iff_lt.mp
    rw [he,he]
    exact hu hij
  let f := fun t => wr9R t + a + b*millsL t + c*millsQ t
  let g := fun t => wr9U t + b + c*millsSlope t
  let k := fun t => wr9P t + c
  have hf (t : ℝ) : HasDerivAt f (g t * millsV t) t := by
    convert (((wr9_R_diff t).add_const a).add
      ((millsL_deriv t).const_mul b)).add ((millsQ_deriv t).const_mul c) using 1
    unfold g
    ring
  have hfx (i : Fin 4) : f (x i) = 0 := by
    unfold f
    rw [← millsCoordinateR_eq,he]
    exact (hz i).2
  obtain ⟨y,hy,hy'⟩ := wr9_rolle (n := 3) hf millsV_pos x hx hfx
  let B := fun t => millsB t/(millsV t)^2
  have hg (t : ℝ) : HasDerivAt g (k t * B t) t := by
    convert ((wr9_U_diff t).add_const b).add ((millsSlope_deriv t).const_mul c) using 1
    unfold k B
    ring
  obtain ⟨z,hz1,hz2⟩ := wr9_rolle (n := 2) hg
    (fun t => div_pos (millsB_pos t) (sq_pos_of_pos (millsV_pos t))) y hy hy'
  have h0 : wr9P (z 0) + c = 0 := hz2 0
  have h1 : wr9P (z 1) + c = 0 := hz2 1
  have hi := tail9_increasing (hz1 (show (0:Fin 2) < 1 by decide))
    (show 0 ≤ wr9P (z 0) by linarith only [h0,hc])
  linarith only [hi,h0,h1]

def tail9Variation (m q d l u : ℝ) :=
  millsCoordinateR u + (m-4*q/m)*millsCoordinateQ u +
    (q+2*q^2/m^2)*u - d - m*q - l*(u-m)

theorem tail9_variation_zero {m q : ℝ} (hm : 0 < m) (hq : m^2 ≤ 4*q)
    (d l : ℝ) : {u : ℝ | 0 < u ∧ tail9Variation m q d l u = 0}.encard ≤ 3 := by
  have hc : m-4*q/m ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hm).mpr (by rwa [← sq]))
  have he : tail9Variation m q d l = fun u => millsCoordinateR u +
      (-d-m*q+l*m)+(q+2*q^2/m^2-l)*u+(m-4*q/m)*millsCoordinateQ u := by
    ext u
    unfold tail9Variation
    ring
  rw [he]
  exact tail9_three_zero _ _ _ hc

end Selection
