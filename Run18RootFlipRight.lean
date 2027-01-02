import Run18RootFlipShift
import Run18RootFlipAlgebra
import Run18RootArcRoot

/-! Move a solution beyond gap ratio one to an ordinary ratio by transposing the last two groups. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootflip18_right (hu : 1 < u) (hz : (u,d) ∈ rootarc18Curve k l m α h) :
    (1/u,u*d) ∈ rootarc18Curve k m l α h := by
  have hn := (zero_lt_one.trans hu).ne'
  have he : 1/u*(u*d) = d := by field_simp
  have ha : orbit11A k m l (1/u) (u*d) = orbit11A k l m u d := by
    rw [orbit11A,orbit11A,rootflip18_last _ _ _ _ _ hu]
  have hb : orbit11B k m l (1/u) (u*d) = orbit11C k l m u d := by
    rw [orbit11B,orbit11C,rootflip18_last _ _ _ _ _ hu,he]
  have hc : orbit11C k m l (1/u) (u*d) = orbit11B k l m u d := by
    rw [orbit11C,orbit11B,rootflip18_last _ _ _ _ _ hu]
  refine ⟨mul_pos (zero_lt_one.trans hu) hz.1,?_,?_⟩
  · change orbit11Power k m l α _ _ = _
    refine Eq.trans ?_ hz.2.1
    change orbit11Power k m l α _ _ = orbit11Power k l m α u d
    rw [orbit11Power,orbit11Power,ha,hb,hc]
    ring
  simp only [rootarc18F,ha,hb,hc]
  exact rootflip18_one hu hz.2.2

end Selection
