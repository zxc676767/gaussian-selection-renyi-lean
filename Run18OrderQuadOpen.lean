import Run18OrderHitIntegral

/-! Each relative neighborhood on a nondegenerate closed rectangle has positive planar measure. This also applies at every edge and corner. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ}
open scoped Classical

def orderquad18D (x y a c : ℝ) := Icc x y ×ˢ Icc a c

theorem orderquad18_open (hxy : x < y) (hac : a < c) (hp : p ∈ orderquad18D x y a c)
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝[orderquad18D x y a c] p) : 0 < volume U := by
  let V := Ioo x y ×ˢ Ioo a c
  have hv : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hc : p ∈ closure V := by
    rw [show V = Ioo x y ×ˢ Ioo a c from rfl,closure_prod_eq,closure_Ioo hxy.ne,
      closure_Ioo hac.ne]
    exact hp
  obtain ⟨W,hw,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨T,ht,ho,hm⟩ := mem_nhds_iff.mp hw
  have he := mem_closure_iff_nhds.mp hc T (ho.mem_nhds hm)
  refine ((ho.inter hv).measure_pos volume he).trans_le (measure_mono ?_)
  intro z hz
  exact hs ⟨ht hz.1,Ioo_subset_Icc_self hz.2.1,Ioo_subset_Icc_self hz.2.2⟩

def orderquad18L (F : ℝ × ℝ → ℝ) (x y a c t : ℝ) :=
  {p ∈ orderquad18D x y a c | F p < t}

theorem orderquad18_meas (hf : ContinuousOn F (orderquad18D x y a c)) (t : ℝ) :
    MeasurableSet (orderquad18L F x y a c t) := by
  have hk : IsClosed (orderquad18D x y a c) := isClosed_Icc.prod isClosed_Icc
  have hl : IsClosed {p ∈ orderquad18D x y a c | t ≤ F p} :=
    hk.isClosed_le continuousOn_const hf
  have he : orderquad18L F x y a c t = orderquad18D x y a c \
      {p ∈ orderquad18D x y a c | t ≤ F p} := by
    ext p
    simp only [orderquad18L,mem_setOf_eq,mem_diff,not_and,not_le]
    tauto
  rw [he]
  exact hk.measurableSet.diff hl.measurableSet

end Selection
