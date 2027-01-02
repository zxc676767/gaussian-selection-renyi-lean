import Run18TraceLawCost
import Run18TailCorrectPrice

/-! The coefficient of the nonlinear correction grows like the square of the moving center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trscale18_identity (hk : 0 < centerlaw18K u) :
    tailcurve18D u = centererr18R u / √(centerlaw18K u) * centerlaw18K u ^ 2 := by
  have hs : 0 < √(centerlaw18K u) := sqrt_pos.mpr hk
  rw [tailcurve18D,tailcurve18K,div_mul_eq_mul_div,eq_div_iff hs.ne']
  calc
    _ = centererr18R u * ((√(centerlaw18K u))^2)^2 := by ring
    _ = _ := by rw [sq_sqrt hk.le]

theorem trscale18_small (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => tailcurve18D (b i)*centerlaw18R (b i)) F (𝓝 0) := by
  have hh := (tailcorr18_price hb).mul (tailcorr18_decay hb 2)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  rw [trscale18_identity hi,mul_assoc]

end Selection
