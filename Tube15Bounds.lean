import Ties15Entries
import Node12Final

noncomputable section
namespace Selection

theorem tube15_root {p u : ℂ} {n : ℕ} (hn : 4 ≤ n) (hu : u^n = p) (h : ‖p‖ ≤ 2) :
    ‖u‖ ≤ 1.3 := by
  by_contra! he
  have he' : 1 ≤ ‖u‖ := by linarith only [he]
  have e : (1.3:ℝ)^4 ≤ ‖p‖ := by
    rw [←hu,norm_pow]
    exact (pow_le_pow_left₀ (by norm_num) he.le 4).trans (pow_le_pow_right₀ he' hn)
  linarith only [e,h]

theorem tube15_det {e f g : ℂ} (he : ‖e‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖e*f+f*g+g*e‖ ≤ 2*(‖e‖+‖f‖) := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  linarith only [norm_nonneg e,mul_le_mul_of_nonneg_right he (norm_nonneg f),
    mul_le_mul_of_nonneg_left hg (norm_nonneg f),mul_le_mul_of_nonneg_right hg (norm_nonneg e)]

theorem tube15_deriv {p u e f g D : ℂ} {b t : ℝ}
    (hp : b/3 < ‖p‖) (hu : ‖u‖ ≤ 1.3)
    (he : ‖e‖ ≤ 1) (hg : ‖g‖ ≤ 1) (hs : ‖e‖+‖f‖ ≤ 10*b)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hd : p*D = (t:ℂ)*(e*f+f*g+g*e)*u) : ‖D‖ < 19.5 := by
  have h1 : 0 ≤ b := by linarith only [hs,norm_nonneg e,norm_nonneg f]
  have h2 : ‖e*f+f*g+g*e‖ ≤ 20*b := (tube15_det he hg).trans (by linarith only [hs])
  have h3 : 0 < ‖p‖ := by linarith only [hp,h1]
  apply lt_of_mul_lt_mul_left _ h3.le
  calc
    ‖p‖ * ‖D‖ = t*‖e*f+f*g+g*e‖*‖u‖ := by
      rw [←norm_mul,hd,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    _ ≤ (1/4)*(20*b)*1.3 := by gcongr
    _ < ‖p‖*19.5 := by linarith only [hp]

end Selection
