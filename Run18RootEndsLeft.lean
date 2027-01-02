import Run18RootLowLeft
import Upper17Ties

/-! The width at the left merger is the normalized two-level value with the two leading multiplicities added. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

set_option maxHeartbeats 700000 in
theorem rootends18_left [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (hs : Orbit11Scale k l m α h 0 d) :
    orbit11Track (k+l) 0 m α h (1/2) = gaussianWidth (B.ray 0 d) := by
  have R : Orbit11Shape (k+l) 0 m (1/2) := ⟨by omega,hm,by norm_num,by norm_num⟩
  have he : orbit11D k l m 0 d = orbit11D (k+l) 0 m (1/2) d := by
    funext t
    simp [orbit11D,pow_add]
  have hp : Orbit11Scale (k+l) 0 m α h (1/2) d :=
    ⟨hs.1,(rootlow18_merge k l m α d).trans hs.2⟩
  rw [orbit11Track,if_neg hm.ne',orbit11_direct_scale R ha hp,orbit11_value R hs.1,
    B.upper17_sum hk]
  simp [orbit11Weight,he]
  ring

end Selection
