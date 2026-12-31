import Triad11Compact
import Cone11Four

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {n : ℕ} {u c : Fin n → ℝ} {α h x y p q : ℝ} {i j k : Fin n}

theorem PriceSolution.triad11_q (hs : PriceSolution α h u c)
    (hx : 0 < x) (hy : 0 < y) (hp : 9/8*x ≤ p)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    9/8*y+y^2/20 ≤ q := by
  let K := logGap (gaussianJ u c)
  let M := gaussianM u c
  let C := (1:ℝ)/10
  have hd : ∀ s, HasDerivAt K (M s) s := gaussianLogGap_deriv hs.law c
  have hxy := lt_add_of_pos_right x hy
  have hF (s : ℝ) : HasDerivAt (fun t => K t - C*t^2/2) (M s-C*s) s := by
    convert (hd s).sub ((((hasDerivAt_id' s).pow 2).const_mul C).div_const 2) using 1
    ring
  have hD (s : ℝ) : HasDerivAt (fun t => M t-C*t) (deriv M s-C) s := by
    simpa only [mul_one] using
      (((gaussianM_smooth hs.law c).1 s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul C))
  have hcc : ConvexOn ℝ (Icc 0 (x+y)) (fun t => K t - C*t^2/2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => (hD t).hasDerivWithinAt)
    intro t ht
    exact sub_nonneg.mpr (hs.near_curvature (interior_subset ht).1)
  have hS := hcc.le_slope_of_hasDerivAt ⟨hx.le,hxy.le⟩
    ⟨hx.le.trans hxy.le,le_rfl⟩ hxy (hF x)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hS
  have hm : 9/8 ≤ M x := le_of_mul_le_mul_right (hp.trans
    (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).2.1) hx
  unfold C K at hS
  linarith only [hS,hr,mul_le_mul_of_nonneg_right hm hy.le]

variable [NeZero n]

set_option maxHeartbeats 1600000 in
theorem PriceSolution.triad11_range (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let x := -c k
    let y := c k-c j
    let q := log (u k/u j)
    y < 4 ∧ q < 9 ∧ 9/8*y+y^2/20 ≤ q ∧ chordF (α-1) q ≤ (1+y/x)^2 := by
  have hv : gaussianM u c (-c j) ≤ 5 ∨ 5/4 ≤ gaussianM u c (-c j)-(-c j) := by
    rcases le_total α 1.1 with hal|hal
    · by_contra! h
      exact hs.inter11_endpoint ha hal hj hjk hki hm hmin h.1.le h.2.le
    obtain ⟨_,hhi,_⟩ := hs.reg_face ha hu hj hjk hki hm hmin
    exact (hhi hal).2.2.2.imp (fun h => h.le) (fun h => h.le)
  have hsign : ∀ s ∈ Ioo 0 (-c k + (c k-c j)), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [show -c k + (c k-c j) = -c j by ring]
    intro s hsi
    have hh := hs.inter11_regular_sign hv hsi.1.le hsi.2.le
    unfold regMargin
    linarith only [hh,sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)]
  obtain ⟨_,hx,hy,hm1,hp0,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,_,_,ht,_⟩ :=
    hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  have hb := sub_pos.mpr ha
  have hp := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  have hq := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨_,_,_,hl,hr,_⟩ := hs.triad11_tilt ha hj hjk hki hm hmin
  obtain ⟨hd,_,hbound⟩ := reg_gaussian hs.law hx hy hb hp hq hl hr hx' hy' hsign
  have hch := triad11_chord hb hp hm1 (sub_pos.mpr hd) (hbound.trans ht)
  exact ⟨hs.cone11_four ha hu hj hjk hki hm hmin,hs.tail11_nine ha hu hj hjk hki hm hmin,
    hs.triad11_q hx hy hp0 hl hr,hch⟩

end Selection
