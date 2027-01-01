import Upper17Region
import Rank8Global

noncomputable section
open Set Real
namespace Selection

variable {n k l : ℕ} [NeZero n] {α h u : ℝ}

def upper17Cut (α : ℝ) : ℕ :=
  let x := rankU (α-1)
  ⌊x*√(2*π)*exp (x^2/2)⌋₊

theorem upper17_cut (α : ℝ) : rankN (rankU (α-1)) ≤ upper17Cut α := by
  let x := rankU (α-1)
  rcases rankN_exact x with h|⟨hj,h⟩
  · change rankN x ≤ _
    rw [h]
    exact Nat.zero_le _
  have hm : gaussianM (nearUniform (rankN x)) 0 (-0) ≤ x := by simpa [rankMean] using h
  have hs : (Finset.univ : Finset (Fin (rankN x))) ⊆ positiveSupport (nearUniform (rankN x)) :=
    fun i _ => mem_positiveSupport.mpr (nearUniform_pos hj i)
  have hc := compact_label_bound (nearUniform_law hj) hm hs (by simp)
  change rankN x ≤ ⌊x*√(2*π)*exp (x^2/2)⌋₊
  apply Nat.le_floor
  simpa using hc

theorem upper17_large_layer (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hn : rankN (rankU (α-1)) < n) {d : ℕ} (hd : 0 < d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} := by
  apply upper17_first ha hh _ hd
  rintro p ⟨hp,he,hm⟩
  simp only [if_true] at hm
  by_cases hr : rankUpper p
  · exact hr.1
  exact (hn.not_le (rank_max_law ha hh.1 hp he hm hr).2.1).elim

theorem upper17_large_finite (ha : 1 < α) (hn : upper17Cut α < n) (h : ℝ) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite := by
  by_cases hh : h ∈ Ioo 0 (log n)
  · rw [←upper17_large_layer ha hh ((upper17_cut α).trans_lt hn) (Nat.zero_lt_succ 0)]
    exact upper16_finite _ _ _ _
  exact upper17_edge ha hh

/-- The scale of a winning three-level ray lies in a compact interval
that is independent of the row, the angular variable and the entropy. -/
theorem upper17_radius_bound (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (hu : u ∈ upper17Wins n α h (k,l)) :
    orbit11Radius k l (n-(k+l)) α h u ≤ 2*rankU (α-1) := by
  obtain ⟨R,lo,hi⟩ := upper17_shape hh hr hu.2.1
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  let B := Orbit11Block.canon H
  let d := orbit11Radius k l (n-(k+l)) α h u
  have hp : Orbit11Opt true α h (orbit11Point α h u H) :=
    (fill15_upper ha hh).mpr ⟨k,l,hr,H,u,hu.2.1,hu.2.2,Equiv.refl _,rfl⟩
  obtain ⟨_,_,_,L⟩ := upper17_levels ha hh hr H hu.2.1
  have hf : ¬rankUpper (orbit11Point α h u H) :=
    fun hr' => hu.1.ne' (L.no_middle hr'.1)
  have hm := hp.2.2
  simp only [if_true] at hm
  obtain ⟨_,_,_,v,hs,hv⟩ := rank_max_law ha hh.1 hp.1 hp.2.1 hm hf
  rw [orbit11Point,if_neg R.right.ne',orbit11_direct_eq R ha lo hi] at hs hv
  obtain ⟨c,hc⟩ := gaussian_price_unique hs.law (B.realized R d) hs.realized
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (R.left.trans_eq B.cardA.symm)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (R.right.trans_eq B.cardC.symm)
  have hi' : 0 < B.ray u d i := by rw [Orbit11Block.ray,B.vecA hi]; exact R.score_pos _ _
  have hj' : 0 < B.ray u d j := by rw [Orbit11Block.ray,B.vecC hj]; exact R.score_pos _ _
  have e := hc i hi'
  have f := hc j hj'
  simp only [Orbit11Block.offsets,B.vecA hi,B.vecC hj] at e f
  change d ≤ _
  linarith only [e,f,(abs_le.mp (hv.1 i j hi' hj')).2]

end Selection