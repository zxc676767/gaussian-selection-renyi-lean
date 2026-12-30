import Cert8Error
import Cert8Max
import Cert8Poly

/-! One local error increases by at most twice the allowed forcing.
The dissipativity holds also on the negative half of the real line. -/
noncomputable section
open Polynomial Set
namespace Selection

def cert8Approx (p : ℕ) (t : ℝ) := cert8Val (cert8Local p) t / (cert8Scale:ℝ)
def cert8Site (c : ℤ) (t : ℝ) := ((c:ℝ)+t)/32

theorem cert8_scale_pos : 0 < (cert8Scale:ℝ) := by norm_num [cert8Scale]

theorem cert8_residual_eq {D : ℝ} (hd : 0 < D) (c t x y a : ℝ) :
    (y/D + ((c+t)/32+a)*a/32) +
      (((c+t)/32+a+x/D)/32)*(x/D-a) =
    (1024*D*y+D*((c+t)*x)+32*(x*x))/(1024*D^2) := by
  field_simp
  ring

theorem cert8_error_force {c : ℤ} (hc : |c| ≤ 736) {p q : ℕ}
    (h : cert8Verify c p q = true) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a : ℝ) :
    |(cert8Slope (cert8Local p) t/(cert8Scale:ℝ) + (cert8Site c t+a)*a/32) +
      ((cert8Site c t+a+cert8Approx p t)/32)*(cert8Approx p t-a)| ≤ 1/10^71 := by
  have hd := cert8_scale_pos
  have he := cert8_error_test hc h ht.1 ht.2
  simp only [cert8Error,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom] at he
  push_cast at he
  rw [cert8Site,cert8Approx,cert8_residual_eq hd,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < 1024*(cert8Scale:ℝ)^2),div_le_iff₀ (by positivity)]
  exact he.trans (by norm_num [cert8Scale,cert8Limit])

theorem cert8_stable {c : ℤ} (hc : |c| ≤ 736) {p q : ℕ} (h : cert8Verify c p q = true)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |cert8Approx p u - gaussianOmega (cert8Site c u)| ≤
    |cert8Approx p 0 - gaussianOmega (cert8Site c 0)| + 2*(1/10^71) := by
  apply cert8_max (f := fun t => cert8Approx p t - gaussianOmega (cert8Site c t))
    (by norm_num) _ hu
  intro t ht
  let x := cert8Site c t
  let a := gaussianOmega x
  have hd : HasDerivAt (cert8Site c) (1/32) t :=
    ((hasDerivAt_id' t).const_add (c:ℝ)).div_const 32
  have hf := (cert8_slope (cert8Local p) t).div_const (cert8Scale:ℝ)
  have hg := (gaussianOmega_deriv x).comp t hd
  have hj : HasDerivAt (fun s => cert8Approx p s-gaussianOmega (cert8Site c s))
      (cert8Slope (cert8Local p) t/(cert8Scale:ℝ) + (x+a)*a/32) t := by
    convert hf.sub hg using 1
    unfold a
    ring
  refine ⟨_,hj,cert8_forcing ?_ (cert8_error_force hc h ht a)⟩
  exact div_nonneg (add_nonneg (millsL_pos x).le
    (div_nonneg (cert8_val_pos h ht.1 ht.2) cert8_scale_pos.le)) (by norm_num)

end Selection
