import Orbit11Recover

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory
variable {n k l m : ℕ} {p c v : Fin n → ℝ} {x y z a u d : ℝ}

theorem orbit11_translate (h : ∀ i, 0 < p i → c i = a + v i) (w : ℝ) :
    gaussianJ p c (a+w) = gaussianJ p v w := by
  unfold gaussianJ
  conv_lhs => rw [← integral_add_right_eq_self _ a]
  apply integral_congr_ae
  filter_upwards with t
  have hK : gaussianK p c (t+a) = gaussianK p v t := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [h i (mem_positiveSupport.mp hi),show t+a-(a+v i) = t-v i by ring]
  rw [hK,show t+a-(a+w) = t-w by ring]

namespace Orbit11Levels
variable (L : Orbit11Levels p k l m x y z)
include L

theorem gaps (hp : Law p) (hc : ∀ i, 0 < p i → p i = gaussianJ p c (c i)) :
    ∃ u d a, Orbit11Shape k l m u ∧ 0 < d ∧ (l = 0 → u = 1/2) ∧
      ∀ i, 0 < p i → c i = a + L.block.offsets u d i := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  have hx := ((L.pos.trans L.low).trans L.top).trans_eq hi.symm
  have hz := L.pos.trans_eq hj.symm
  have hJ := gaussianJ_strictMono hp c
  have h₁ := hi.symm.trans (hc i hx)
  have h₃ := hj.symm.trans (hc j hz)
  have hji : c j < c i := hJ.lt_iff_lt.mp (h₃.symm.trans_lt ((L.low.trans L.top).trans_eq h₁))
  let d := c i - c j
  have hd : 0 < d := sub_pos.mpr hji
  have hm : ∃ u, 0 < u ∧ u < 1 ∧ (l = 0 → u = 1/2) ∧
      ∀ t, p t = y → c t = c i + -(u*d) := by
    by_cases hl : l = 0
    · exact ⟨1/2,by norm_num,by norm_num,fun _ => rfl,fun t h => (L.noe_b hl t h).elim⟩
    obtain ⟨r,hr⟩ := L.exists_b (Nat.pos_of_ne_zero hl)
    have hy := (L.pos.trans L.low).trans_eq hr.symm
    have h₂ := hr.symm.trans (hc r hy)
    have hri : c r < c i := hJ.lt_iff_lt.mp (h₂.symm.trans_lt (L.top.trans_eq h₁))
    have hjr : c j < c r := hJ.lt_iff_lt.mp (h₃.symm.trans_lt (L.low.trans_eq h₂))
    refine ⟨(c i-c r)/d,div_pos (sub_pos.mpr hri) hd,
      (div_lt_one hd).mpr (sub_lt_sub_left hjr _),fun h => (hl h).elim,?_⟩
    intro t ht
    have hpos := (L.pos.trans L.low).trans_eq ht.symm
    have he : c t = c r := hJ.injective ((hc t hpos).symm.trans (ht.trans h₂))
    rw [he,div_mul_cancel₀ _ hd.ne']
    ring
  obtain ⟨u,hu,hv,hp',ht⟩ := hm
  refine ⟨u,d,c i,⟨L.left,L.right,hu,hv⟩,hd,hp',?_⟩
  intro t hx
  unfold Orbit11Block.offsets
  rcases L.cover t with e|e|e|e
  · rw [L.block.vecA (mem_massClass.mpr e),add_zero]
    exact hJ.injective ((hc t hx).symm.trans (e.trans h₁))
  · rw [L.block.vecB (mem_massClass.mpr e)]
    exact ht t e
  · rw [L.block.vecC (mem_massClass.mpr e)]
    have he : c t = c j := hJ.injective ((hc t hx).symm.trans (e.trans h₃))
    rw [he]
    unfold d
    ring
  exact (hx.ne' e).elim

theorem represent [NeZero n] (hp : Law p) :
    ∃ u d, Orbit11Shape k l m u ∧ 0 < d ∧ (l = 0 → u = 1/2) ∧
      p = L.block.ray u d := by
  obtain ⟨hz,hz',ht⟩ := canonical_scores n
  obtain ⟨c,hm,_⟩ := prescribed_selection hz (fun i => measurable_pi_apply i) hz' ht hp
  have hc := calibrated_gaussianJ hm
  obtain ⟨u,d,a,H,hd,hu,hv⟩ := L.gaps hp hc
  refine ⟨u,d,H,hd,hu,?_⟩
  ext i
  by_cases hi : 0 < p i
  · have he := hc i hi
    rw [hv i hi,orbit11_translate hv] at he
    exact he.trans (L.block.ray_score L.support u d (L.support ▸ mem_positiveSupport.mpr hi))
  have hne : i ∉ L.block.support := by rwa [← L.support,mem_positiveSupport]
  rw [Orbit11Block.ray,L.block.vecZero hne]
  exact le_antisymm (le_of_not_gt hi) (hp.1 i)

end Orbit11Levels

end Selection
