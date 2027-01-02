import Run18PeakChargeSlope

/-! Reach a prescribed positive charge difference before a step equal to its square root. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}
variable {w d : ℝ} {W X Y : ι → ℝ}

theorem peakreach18_step (hu : 0 < u) (hd : 0 < d)
    (hs : ∀ z ∈ Icc x (x+√d), 0 < z ∧ centerlaw18R u*z < w)
    (hl : √d < sec18S (peakch18C u w) x (x+√d)) :
    ∃ y ∈ Ioc x (x+√d), peakch18C u w y - peakch18C u w x = d := by
  have hp := Real.sqrt_pos.mpr hd
  have hc : ContinuousOn (peakch18C u w) (Icc x (x+√d)) :=
    fun z hz => (peakch18_d hu (hs z hz).1 (hs z hz).2).continuousAt.continuousWithinAt
  rw [sec18S,add_sub_cancel_left,lt_div_iff₀ hp,← sq,sq_sqrt hd.le] at hl
  have hm : peakch18C u w x+d ∈ Icc (peakch18C u w x) (peakch18C u w (x+√d)) :=
    ⟨le_add_of_nonneg_right hd.le,by linarith only [hl]⟩
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (le_add_of_nonneg_right hp.le) hc hm
  refine ⟨y,⟨lt_of_le_of_ne hy.1 ?_,hy.2⟩,by linarith only [he]⟩
  rintro rfl
  linarith only [hd,he]

end Selection
