import Run18PhaseOrderRise
import Run18PhaseOrderExtreme

/-! A sign on the half-open interval is enough for a strict endpoint comparison. The result does not require nonvanishing of a probability derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}
open MeasureTheory

theorem phaseorder18_segments (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hu : 0 < u) (hv : v < 1) (huv : u < v) :
    ((∀ t ∈ Ico u v, 0 < rootdirect18F k l m α h t) →
      orbit11Track k l m α h u < orbit11Track k l m α h v) ∧
    ((∀ t ∈ Ioc u v, rootdirect18F k l m α h t < 0) →
      orbit11Track k l m α h v < orbit11Track k l m α h u) := by
  have hsub : Icc u v ⊆ Ioo (0:ℝ) 1 := fun _ ht =>
    ⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩
  have hc : ContinuousOn (orbit11Track k l m α h) (Icc u v) :=
    fun t ht => (phasewidth18_interior ha hk hl hm lo hi t (hsub ht)).continuousAt.continuousWithinAt
  let D := fun t x => rootdirect18F k l m α h t - (x-t)*phaselow18Gap k l m α h t
  have he (t : ℝ) : D t t = rootdirect18F k l m α h t := by simp [D]
  have hd (t : ℝ) : ContinuousAt (D t) t :=
    continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
  constructor
  · intro hp
    refine phaseorder18_max_right huv hc ?_
    intro t ht
    have ht' : 0 < D t t := by rw [he]; exact hp t ht
    have hpos : ∀ᶠ x in 𝓝 t, 0 < D t x := (hd t).eventually (lt_mem_nhds ht')
    obtain ⟨x,hx,hp'⟩ := ((show ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t v from Ioo_mem_nhdsGT ht.2).and
      (hpos.filter_mono nhdsWithin_le_nhds)).exists
    have hx' : x ∈ Icc u v := ⟨ht.1.trans hx.1.le,hx.2.le⟩
    exact ⟨x,hx',phaseorder18_rise ha hk hl hm lo hi (hsub ⟨ht.1,ht.2.le⟩) (hsub hx')
      (mul_pos (sub_pos.mpr hx.1) hp')⟩
  intro hn
  refine phaseorder18_max_left huv hc ?_
  intro t ht
  have ht' : D t t < 0 := by rw [he]; exact hn t ht
  have hneg : ∀ᶠ x in 𝓝 t, D t x < 0 := (hd t).eventually (gt_mem_nhds ht')
  obtain ⟨x,hx,hn'⟩ := ((show ∀ᶠ x in 𝓝[<] t, x ∈ Ioo u t from Ioo_mem_nhdsLT ht.1).and
    (hneg.filter_mono nhdsWithin_le_nhds)).exists
  have hx' : x ∈ Icc u v := ⟨hx.1.le,hx.2.le.trans ht.2⟩
  exact ⟨x,hx',phaseorder18_rise ha hk hl hm lo hi (hsub ⟨ht.1.le,ht.2⟩) (hsub hx')
    (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) hn')⟩

end Selection
