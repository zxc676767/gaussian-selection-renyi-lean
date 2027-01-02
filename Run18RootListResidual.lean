import Run18RootFinResult
import Run18RootDepthBound

/-! The open zero set for the angular residual is exactly the normalized root set on every admissible triple. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem rootlist18_residual (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootdepth18Set (orbit11Residual k l m α h) 0 1 =
      {u : ℝ | Orbit11Root k l m α h u} := by
  ext u
  constructor
  · rintro ⟨hu,hz⟩
    exact ⟨⟨hk,hm,hu.1,hu.2⟩,lo,hi,fun e => (hl.ne' e).elim,fun _ => hz⟩
  intro R
  change Orbit11Root k l m α h u at R
  exact ⟨⟨R.shape.middle,R.shape.bound⟩,R.triple hl⟩

theorem rootlist18_finite (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    (rootdepth18Set (orbit11Residual k l m α h) 0 1).Finite := by
  rw [rootlist18_residual hk hl hm lo hi]
  exact rootfin18_result ha hr h

end Selection
