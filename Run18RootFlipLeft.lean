import Run18RootFlipShift
import Run18RootFlipAlgebra
import Run18RootArcRoot

/-! Move a solution at a negative gap ratio to an ordinary positive ratio by transposing the two leading groups. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootflip18_left (hu : u < 0) (hz : (u,d) ∈ rootarc18Curve k l m α h) :
    (-u/(1-u),(1-u)*d) ∈ rootarc18Curve l k m α h := by
  have hn : 1-u ≠ 0 := by linarith
  have he : -u/(1-u)*((1-u)*d) = -(u*d) := by field_simp; ring
  have ha : orbit11A l k m (-u/(1-u)) ((1-u)*d) = orbit11B k l m u d := by
    rw [orbit11A,orbit11B,rootflip18_first _ _ _ _ _ hu,zero_sub]
  have hb : orbit11B l k m (-u/(1-u)) ((1-u)*d) = orbit11A k l m u d := by
    rw [orbit11B,orbit11A,rootflip18_first _ _ _ _ _ hu,he,neg_neg,sub_self]
  have hc : orbit11C l k m (-u/(1-u)) ((1-u)*d) = orbit11C k l m u d := by
    rw [orbit11C,orbit11C,rootflip18_first _ _ _ _ _ hu,
      show -((1-u)*d)-u*d = -d by ring]
  refine ⟨mul_pos (sub_pos.mpr (hu.trans zero_lt_one)) hz.1,?_,?_⟩
  · change orbit11Power l k m α _ _ = _
    refine Eq.trans ?_ hz.2.1
    change orbit11Power l k m α _ _ = orbit11Power k l m α u d
    rw [orbit11Power,orbit11Power,ha,hb,hc,add_comm ((l:ℝ)*_)]
  simp only [rootarc18F,ha,hb,hc]
  exact rootflip18_zero hu hz.2.2

end Selection
