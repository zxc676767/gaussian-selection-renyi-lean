import Upper17Radial
import Upper17Rigidity

noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h : ℝ}

theorem upper17_smooth (B : Orbit11Block n k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ha : 1 < α) : Upper17Smooth B α := by
  have hp := upper17_analyticP hk hl hm α
  have hw := upper17_analyticW B hk hl hm
  refine ⟨continuous_iff_continuousAt.mpr (fun z => (hp z).continuousAt),
    continuous_iff_continuousAt.mpr (fun z => (hw z).continuousAt),
    fun z hu hd => ⟨hp z,hw z,?_⟩⟩
  have h : HasDerivAt (fun d => (z.1,d)) ((0,1) : Upper17Plane) z.2 :=
    (hasDerivAt_const z.2 z.1).prod (hasDerivAt_id' z.2)
  have he := ((hp z).differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 h).deriv
  exact ne_of_gt ((upper17_radial B hk hl hm ha hu hd).trans_eq he)

theorem upper17_rows (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) : Upper17Rows n α h := by
  intro k l hr hl
  obtain ⟨R,_,_⟩ := upper17_shape hh hr (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  exact ⟨Orbit11Block.canon H, upper17_smooth _ R.left hl R.right ha⟩

theorem upper17_finite_ne_three (ha : 1 < α) (hn : n ≠ 3) (h : ℝ) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite := by
  by_cases hh : h ∈ Ioo 0 (log n)
  · exact upper17_regular_finite ha hh hn (upper17_rows ha hh)
  exact upper17_edge ha hh

end Selection