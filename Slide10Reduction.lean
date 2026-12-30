import Slide10Pure

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

/-- The extremum over all nondecreasing log-concave tilts equals a maximum
over constant multiples of rays. There is no external attainment or sign hypothesis. -/
theorem slide10_reduction :
    ∃ x ∈ Icc (0:ℝ) 10, ∃ S : Set ℝ, Slide10Ray S ∧
      ∃ C > (0:ℝ), Cap10Law x (slide10Ray S C) ∧ Cap10Best x (slide10Ray S C) := by
  obtain ⟨x,p,h,hb⟩ := cap10_global
  obtain ⟨C,hC,S,hS,he⟩ := slide10_pure h hb
  let q := slide10Ray S C
  have hd : osc9Density x p =ᵐ[volume] osc9Density x q := by
    filter_upwards [he] with t ht
    unfold osc9Density q
    rw [ht]
  have hm (g : ℝ → ℝ) : cap10Int x p g = cap10Int x q g := by
    apply integral_congr_ae
    filter_upwards [hd] with t ht
    rw [ht]
  have hz : cap10M x p = cap10M x q := hm _
  refine ⟨x,⟨h.offset,h.x_le⟩,S,hS,C,hC,slide10_ray_law hS hC h.offset
    ((integral_congr_ae hd).symm.trans h.mass) (hz.symm.trans_le h.cap),?_⟩
  have hv : cap10D x p = cap10D x q := by rw [cap10D,cap10D,hz,hm millsQ,hm wr9R]
  exact fun y r hr => (hb y r hr).trans_eq hv

def Slide10Test : Prop :=
  ∀ x ∈ Icc (0:ℝ) 10, ∀ S : Set ℝ, Slide10Ray S → ∀ C > (0:ℝ),
    (∫ t, osc9Density x (slide10Ray S C) t) = 1 →
    cap10M x (slide10Ray S C) ≤ 5 → cap10D x (slide10Ray S C) < 0

theorem slide10_uniform_iff :
    Slide10Test ↔ ∃ ε > (0:ℝ), ∀ x p, Cap10Law x p → cap10D x p ≤ -ε := by
  constructor
  · intro ht
    obtain ⟨x,hx,S,hs,C,hc,h,hb⟩ := slide10_reduction
    exact ⟨_,neg_pos.mpr (ht x hx S hs C hc h.mass h.cap),
      fun y p hp => (hb y p hp).trans_eq (neg_neg _).symm⟩
  rintro ⟨ε,hε,h⟩ x hx S hs C hc h1 h5
  exact (h _ _ (slide10_ray_law hs hc hx.1 h1 h5)).trans_lt (neg_lt_zero.mpr hε)

theorem slide10_strict_iff :
    (∀ x p, Cap10Law x p → cap10D x p < 0) ↔ Slide10Test := by
  refine ⟨fun h _ hx _ hs _ hc h1 h5 => h _ _ (slide10_ray_law hs hc hx.1 h1 h5),?_⟩
  intro h
  obtain ⟨_,hε,hh⟩ := slide10_uniform_iff.mp h
  exact fun x p hp => (hh x p hp).trans_lt (neg_lt_zero.mpr hε)

end Selection
