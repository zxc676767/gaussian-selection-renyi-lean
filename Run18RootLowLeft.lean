import Upper17Smooth

/-! At zero gap ratio the first and middle groups merge. A finite positive scale there requires entropy strictly above their combined logarithmic size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootlow18_merge (k l m : ℕ) (α d : ℝ) :
    orbit11Power (k+l) 0 m α (1/2) d = orbit11Power k l m α 0 d := by
  have he : orbit11D k l m 0 d = orbit11D (k+l) 0 m (1/2) d := by
    funext t
    simp [orbit11D,pow_add]
  simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,he]
  ring

theorem rootlow18_left (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (hd : 0 < d) (hp : upper17P k l m α (0,d) = exp ((1-α)*h)) :
    log ↑(k+l : ℕ) < h := by
  have R : Orbit11Shape (k+l) 0 m (1/2) := ⟨by omega,hm,by norm_num,by norm_num⟩
  exact (R.scale_range ha (show Orbit11Scale (k+l) 0 m α h (1/2) d from
    ⟨hd,(rootlow18_merge k l m α d).trans hp⟩)).1

end Selection
