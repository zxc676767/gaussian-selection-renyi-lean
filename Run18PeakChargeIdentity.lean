import Run18PeakChargeBase

/-! Subtracting two charge values cancels the entire contribution of the fixed coordinates. -/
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

theorem peakch18_value (hne : j ≠ i) (hu : 0 < u) (hp : Law (peakmove18P p i j u y))
    (he : entropy (1+u) (peakmove18P p i j u y) = h) :
    tailcharge18B u h / (1+u) =
      peakch18C u (p i+p j) y -
        peakmove18Other p i j (fun z => z^(1+u))/(centerlaw18R u*(1+u)) := by
  rw [tailcharge18B,←tailmass18_power hp hu he,peakmove18_sum hne p u y
    (fun z => z^(1+u)),peakch18C]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem peakch18_change (hne : j ≠ i) (hu : 0 < u) (hp : Law p)
    (hh : entropy (1+u) p = h) (hy : Law (peakmove18P p i j u y))
    (he : entropy (1+u) (peakmove18P p i j u y) = s) :
    tailcharge18B u s / (1+u) - tailcharge18B u h / (1+u) =
      peakch18C u (p i+p j) y - peakch18C u (p i+p j) (p j/centerlaw18R u) := by
  have h0 := peakmove18_eq i j p u
  have ha := peakch18_value (p:=p) (y:=p j/centerlaw18R u) (h:=h)
    hne hu (by rwa [h0]) (by rwa [h0])
  rw [peakch18_value hne hu hy he,ha,sub_sub_sub_cancel_right]

theorem peakch18_mass (hne : j ≠ i) (hu : 0 < u) (hp : Law p)
    (hh : entropy (1+u) p = h) (hy : Law (peakmove18P p i j u y))
    (he : entropy (1+u) (peakmove18P p i j u y) = s) :
    centerlaw18M u s - centerlaw18M u h =
      (1+u)/centerlaw18D u *
        (peakch18C u (p i+p j) y - peakch18C u (p i+p j) (p j/centerlaw18R u)) := by
  rw [←peakch18_change hne hu hp hh hy he,←sub_div,div_mul_eq_mul_div,
    mul_div_cancel₀ _ (by positivity : 1+u ≠ 0),centerlaw18M,centerlaw18M,
    tailcharge18B,tailcharge18B]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Selection
