import Run18RootLowLeft

/-! Existence of finite positive scales at the two mergers. The left merger needs the higher entropy range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasechart18_right (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ d, Orbit11Scale k l m α h 1 d := by
  have R : Orbit11Shape k 0 (l+m) (1/2) := ⟨hk,by omega,by norm_num,by norm_num⟩
  obtain ⟨d,hd,_⟩ := R.scale_unique ha lo (by simpa [add_assoc] using hi)
  have he : orbit11D k l m 1 d = orbit11D k 0 (l+m) (1/2) d := by
    funext t
    simp [orbit11D,pow_add,mul_assoc]
  have hw : orbit11Power k 0 (l+m) α (1/2) d = orbit11Power k l m α 1 d := by
    simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,he]
    ring
  exact ⟨d,hd.1,hw.symm.trans hd.2⟩

theorem phasechart18_left (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (lo : log ↑(k+l : ℕ) < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ d, Orbit11Scale k l m α h 0 d := by
  have R : Orbit11Shape (k+l) 0 m (1/2) := ⟨by omega,hm,by norm_num,by norm_num⟩
  obtain ⟨d,hd,_⟩ := R.scale_unique ha lo (by simpa using hi)
  exact ⟨d,hd.1,(rootlow18_merge k l m α d).symm.trans hd.2⟩

end Selection
