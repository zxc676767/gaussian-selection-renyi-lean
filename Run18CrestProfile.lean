import Run18CrestRoot

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Classical

def crest18U (d : ℝ) : ℝ :=
  if hd : d ∈ Icc (0:ℝ) (floor18Z/2) then Classical.choose (crest18_exists hd)
  else max (floor18Z-d) 0

variable {a b d e u v : ℝ}

theorem crest18_root (hd : d ∈ Icc (0:ℝ) (floor18Z/2)) : Crest18Root d (crest18U d) := by
  rw [crest18U,dif_pos hd]
  exact Classical.choose_spec (crest18_exists hd)

theorem crest18_zero : crest18U 0 = floor18Z := by
  have hz := floor18_z_pos
  have hd : (0:ℝ) ∈ Icc 0 (floor18Z/2) := ⟨le_rfl,(half_pos hz).le⟩
  apply (crest18_root hd).unique
  refine ⟨hd,⟨by linarith only [hz],dagger18_point.bounds.1.le⟩,?_⟩
  simp only [crest18I,zero_add,(floor18_unique hz).mpr rfl,sqrt_zero,zero_mul,add_zero,sub_self]

theorem crest18_mid : crest18U (floor18Z/2) = floor18Z/2 := by
  have hz := floor18_z_pos
  have hd := right_mem_Icc.mpr (half_pos hz).le
  apply (crest18_root hd).unique
  refine ⟨hd,⟨le_rfl,by linarith only [hz,dagger18_point.bounds.1]⟩,?_⟩
  rw [crest18I,add_halves,(floor18_unique hz).mpr rfl,←sq,sq_sqrt (half_pos hz).le]
  ring

theorem crest18_end (hd : floor18Z/2 ≤ d) : crest18U d = max (floor18Z-d) 0 := by
  rcases hd.eq_or_lt with h|h
  · rw [←h,crest18_mid,max_eq_left (by linarith only [floor18_z_pos])]
    ring
  rw [crest18U,dif_neg (show d ∉ Icc (0:ℝ) (floor18Z/2) from fun h' => h.not_le h'.2)]

theorem crest18_peak : rare18D ∈ Ioo (0:ℝ) (floor18Z/2) ∧ crest18U rare18D = dagger18Z := by
  have ht : rare18D < floor18Z/2 := by
    rw [rare18_d.2.1]
    linarith only [dagger18_point.bounds.2.2.2,floor18_z_two]
  have hd : rare18D ∈ Icc (0:ℝ) (floor18Z/2) := ⟨rare18_d.1.le,ht.le⟩
  exact ⟨⟨rare18_d.1,ht⟩,(crest18_root hd).unique
    ⟨hd,⟨by linarith only [floor18_z_pos,dagger18_point.bounds.1],le_rfl⟩,crest18_contact⟩⟩

end Selection
