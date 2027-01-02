import Upper17Ties

/-! The width at the right merger is the normalized two-level value with the two trailing multiplicities added. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

set_option maxHeartbeats 700000 in
theorem rootends18_right [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hm : 0 < m) (hs : Orbit11Scale k l m α h 1 d) :
    orbit11Track k 0 (l+m) α h (1/2) = gaussianWidth (B.ray 1 d) := by
  have R : Orbit11Shape k 0 (l+m) (1/2) := ⟨hk,by omega,by norm_num,by norm_num⟩
  have he : orbit11D k l m 1 d = orbit11D k 0 (l+m) (1/2) d := by
    funext t
    simp [orbit11D,pow_add,mul_assoc]
  have hw : orbit11Power k 0 (l+m) α (1/2) d = orbit11Power k l m α 1 d := by
    simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,he]
    ring
  have hp : Orbit11Scale k 0 (l+m) α h (1/2) d := ⟨hs.1,hw.trans hs.2⟩
  rw [orbit11Track,if_neg R.right.ne',orbit11_direct_scale R ha hp,orbit11_value R hs.1,
    B.upper17_sum hk]
  simp [orbit11Weight,he]
  ring

end Selection
