import Power10Charts
import Power10Low

noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 7000000
set_option maxRecDepth 4000

def power10A (d y : ℝ) := 1.68-1.48*d+0.46*y-0.51*d*y
def power10B (d y : ℝ) := 0.03+0.39*d+0.2*y-0.05*d*y
def power10L (d y : ℝ) := 3.65-5.01*d+1.47*y-1.55*d*y
def power10F (d y x : ℝ) := x^2*(power10A d y+power10B d y*x)
def power10N (d y x : ℝ) := x*(2*power10A d y+3*power10B d y*x)
def power10D (x : ℝ) := 1+0.55*x+0.15125*x^2
def power10R (x : ℝ) := x*power10D x+0.6975*x*(1+0.275*x)
def power10S (d y x : ℝ) :=
  power10F d y x*power10R x-power10N d y x*power10D x-
    ((1.28+d+y)*(x-d)^3+2.4*(x-d)^2-power10L d y*(x-d)-1.675)*power10D x
def power10T (d y x : ℝ) :=
  power10S d y x*power10P (y+x)+
  (power10N d y x-((1.28+d+y)*(4.635+4.12*(y+x)-3*(1.28+d+y))+2.4))*power10D x

theorem power10_chart_unscale {d y x X D Y : ℝ} (hX : 0 < X) (hD : 0 < D) (hY : 0 < Y)
    (h : power10Verify (x*X) X (d*D) D (y*Y) Y) :
    0 ≤ power10S d y x ∧ 0 ≤ power10T d y x := by
  dsimp only [power10Verify] at h
  have hA : 1.68*D*Y-1.48*(d*D)*Y+0.46*(y*Y)*D-0.51*(d*D)*(y*Y) =
      power10A d y * D * Y := by unfold power10A;ring
  have hB : 0.03*D*Y+0.39*(d*D)*Y+0.2*(y*Y)*D-0.05*(d*D)*(y*Y) =
      power10B d y * D * Y := by unfold power10B;ring
  have hL : 3.65*D*Y-5.01*(d*D)*Y+1.47*(y*Y)*D-1.55*(d*D)*(y*Y) =
      power10L d y * D * Y := by unfold power10L;ring
  have hh : X^2+0.55*(x*X)*X+0.15125*(x*X)^2 = power10D x * X^2 := by
    unfold power10D
    ring
  have hr : x*X*(power10D x * X^2)+0.6975*(x*X)*(X+0.275*(x*X))*X =
      power10R x * X^3 := by unfold power10R;ring
  rw [hA,hB,hL,hh,hr] at h
  obtain ⟨h1,h2⟩ := h
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < X^6*D^4*Y by positivity)
    unfold power10S power10F power10N
    linear_combination h1
  apply le_of_mul_le_mul_right _ (show 0 < X^9*D^4*Y^4 by positivity)
  unfold power10T power10P power10S power10F power10N
  linear_combination h2

theorem power10_flux_signs {d y x : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1.05) : 0 ≤ power10S d y x ∧ 0 ≤ power10T d y x := by
  obtain ⟨X,D,Y,hX,hD,hY,hh⟩ := power10_cover hx hd hu hy hv
  exact power10_chart_unscale hX hD hY hh

theorem power10_flux_pos {d y x : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1.05) : 0 ≤ power10F d y x := by
  have hA : 0 ≤ power10A d y := by
    unfold power10A
    linarith only [hu,hv,mul_le_mul_of_nonneg_right hu hy]
  have hB : 0 ≤ power10B d y := by
    unfold power10B
    linarith only [hd,hy,mul_le_mul_of_nonneg_right hu hy]
  exact mul_nonneg (sq_nonneg x) (add_nonneg hA (mul_nonneg hB hx))

theorem power10_flux_diff (d y x : ℝ) :
    HasDerivAt (power10F d y) (power10N d y x) x := by
  have h := hasDerivAt_id' x
  unfold power10F power10N
  convert (h.pow 2).mul ((h.const_mul (power10B d y)).const_add (power10A d y)) using 1
  norm_num
  ring

end Selection
