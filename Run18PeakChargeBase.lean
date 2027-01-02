import Run18TraceTransferResult
import Run18PeakMoveBase

/-! Use the actual combined mass of the two varying labels in the power deficit. -/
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

def peakch18C (u w y : ℝ) :=
  (1-(w-centerlaw18R u*y)^(1+u)-(centerlaw18R u*y)^(1+u))/(centerlaw18R u*(1+u))

def peakch18G (u w y : ℝ) := (w-centerlaw18R u*y)^u - (centerlaw18R u*y)^u

theorem peakch18_one (u : ℝ) : peakch18C u 1 = tailcurve18C 1 u := by
  ext y
  simp [peakch18C,tailcurve18C]

theorem peakch18_d (hu : 0 < u) (hy : 0 < y) (hw : centerlaw18R u*y < w) :
    HasDerivAt (peakch18C u w) (peakch18G u w y) y := by
  have hr := centerlaw18_radius u
  have h1 : HasDerivAt (fun z => w-centerlaw18R u*z) (-(centerlaw18R u)) y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (centerlaw18R u)).const_sub w
  have ht := (((h1.rpow_const (p:=1+u) (Or.inl (sub_pos.mpr hw).ne')).const_sub 1).sub
    (tracech18_bottom hy u (1+u))).div_const (centerlaw18R u*(1+u))
  rw [show 1+u-1 = u by ring] at ht
  convert ht using 1
  unfold peakch18G
  field_simp
  ring

end Selection
