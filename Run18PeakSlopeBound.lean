import Run18PeakPinBase
import Run18TraceChartResult

/-! A split winner followed by an equal-tail winner bounds every feasible centered secant from the split winner by the equal-tail secant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {q : Fin (n+1) → ℝ}

def peakslope18Z (u h : ℝ) (p : Fin (n+1) → ℝ) :=
  tailcurve18K u * (gaussianWidth p / centerlaw18R u) -
    tailcurve18D u * (tailcharge18B u h/(1+u))

def peakslope18S (u x y : ℝ) (p q : Fin (n+1) → ℝ) :=
  (peakslope18Z u y q - peakslope18Z u x p) / (centerlaw18M u y-centerlaw18M u x)

theorem peakslope18_order (u h : ℝ) (hw : gaussianWidth p ≤ gaussianWidth q) :
    peakslope18Z u h p ≤ peakslope18Z u h q := by
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hw (centerlaw18_radius u).le) (tailcurve18_K_nonneg u)) le_rfl

theorem peakslope18_bound {c : ℕ} {P Q : Fin (c+1+1) → ℝ}
    (hu : 0 < u) (hd : 0 < centerlaw18D u)
    (hx : x ∈ Ioo 0 (log 2)) (hy : y ∈ Ioo 0 (log 2)) (hxy : x < y)
    (hp : Orbit11Opt true (1+u) x P)
    (hq : Law Q) (he : entropy (1+u) Q = y) (hf : peakpin18Flat c u y) :
    peakslope18S u x y P Q ≤ trchart18S (c+1) u x y := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨hr,hg,_,hw⟩ := tailbr18_feasible (Nat.succ_pos c) le_rfl ha hx
  obtain ⟨z,hz,ht⟩ := hf
  have hv := tailbr18_value (Nat.succ_pos c) le_rfl ha hy hz.1 hz.2.1 ht
  have hs : IsMaxOn gaussianWidth {r | Law r ∧ entropy (1+u) r = x} P := hp.2.2
  have hs' : IsMaxOn gaussianWidth {r | Law r ∧ entropy (1+u) r = y} z := hz.2.2
  have h1 := peakslope18_order u x (isMaxOn_iff.mp hs _ ⟨hr,hg⟩)
  have h2 := peakslope18_order u y (isMaxOn_iff.mp hs' _ ⟨hq,he⟩)
  rw [peakslope18Z,hw] at h1
  rw [peakslope18Z,peakslope18Z,hv] at h2
  exact div_le_div_of_nonneg_right (sub_le_sub h2 h1)
    (sub_nonneg.mpr ((centerlaw18_mono hu hd hxy).le))

end Selection
