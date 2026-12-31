import Triad11Factors

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

/-- The second triple is obtained by moving two prices towards each
other. This relation also records the Gaussian scale factor. -/
structure Triad11Swap (a b c u v w k : ℝ) : Prop where
  hz : a+b+c = 0
  hw : w ∈ Icc 0 1
  hu : u = w*a+(1-w)*b
  hv : v = w*b+(1-w)*a
  hk : k*triad11Scale u v c = triad11Scale a b c

variable {a b c u v w k B : ℝ}

theorem triad11_swap (hz : a+b+c = 0) (hw : w ∈ Icc (0:ℝ) 1) :
    Triad11Swap a b c (w*a+(1-w)*b) (w*b+(1-w)*a) w
      (exp (-(w*(1-w)*(a-b)^2))) := by
  refine ⟨hz,hw,rfl,rfl,?_⟩
  unfold triad11Scale
  rw [← exp_add]
  congr 1
  ring

def triad11SwapExcess (a b c u v w : ℝ) (x : Triad11Vec) :=
  triad11Scale a b c * (w*exp (triad11Lin a b c x)+(1-w)*exp (triad11Lin b a c x)-
    exp (triad11Lin u v c x))

theorem Triad11Swap.nonnegative (h : Triad11Swap a b c u v w k) (x : Triad11Vec) :
    0 ≤ triad11SwapExcess a b c u v w x := by
  have he : triad11Lin u v c x = w*triad11Lin a b c x+(1-w)*triad11Lin b a c x := by
    rw [h.hu,h.hv]
    unfold triad11Lin
    ring
  unfold triad11SwapExcess
  apply mul_nonneg (exp_pos _).le
  rw [sub_nonneg,he]
  simpa only [one_mul] using triad11_exp_convex h.hw.1 (sub_nonneg.mpr h.hw.2) (by ring)
    (triad11Lin a b c x) (triad11Lin b a c x) 1

theorem Triad11Swap.factor (h : Triad11Swap a b c u v w k) (x : Triad11Vec) (s : ℝ) :
    w*triad11Density (x+triad11Shift ![a,b,c] s)+
      (1-w)*triad11Density (x+triad11Shift ![b,a,c] s)-
      k*triad11Density (x+triad11Shift ![u,v,c] s) =
      triad11SwapExcess a b c u v w x * triad11Density (x+triad11Shift 0 s) := by
  have hz : u+v+c = 0 := by rw [h.hu,h.hv];linarith only [h.hz]
  rw [triad11_shift_factor h.hz,triad11_shift_factor (show b+a+c = 0 by linarith only [h.hz]),
    triad11_shift_factor hz,
    show triad11Scale b a c = triad11Scale a b c by unfold triad11Scale;congr 1;ring]
  unfold triad11SwapExcess
  rw [← h.hk]
  ring

def triad11SwapResidual (a b c u v w k : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  w*Triad11Observe f ![a,b,c] s+(1-w)*Triad11Observe f ![b,a,c] s-
    k*Triad11Observe f ![u,v,c] s

theorem Triad11Swap.laplace (h : Triad11Swap a b c u v w k) {f : ℝ → ℝ}
    (hf : ∀ z, 0 ≤ f z)
    (hi : ∀ (p : Triad11Vec) (s : ℝ),
      Integrable (fun x => f (supportMax triad11N p x-s)) (gaussianSpace 3)) :
    Triad11Laplace (triad11SwapResidual a b c u v w k f) := by
  let W := fun x => triad11SwapExcess a b c u v w x * triad11Density x * f (triad11Max x)
  refine ⟨W,fun x => mul_nonneg (mul_nonneg (h.nonnegative x)
    (triad11_density_pos _)) (hf _),?_⟩
  intro s
  let g := fun p => triad11Readout f p s
  let G := fun x => w*g ![a,b,c] x+(1-w)*g ![b,a,c] x - k*g ![u,v,c] x
  have h1 (x : Triad11Vec) : G x =
      triad11SwapExcess a b c u v w x * triad11Density (x+triad11Shift 0 s) *
        f (triad11Max x) := by
    rw [← h.factor]
    unfold G g triad11Readout
    ring
  have h2 : (fun x => exp (-triad11Sum x*s)*W x) = fun x => exp (3*s^2/2)*G x := by
    funext x
    rw [h1]
    unfold W
    linear_combination -(triad11SwapExcess a b c u v w x * f (triad11Max x)) *
      triad11_shift_zero x s
  rw [h2]
  have hk (p) : Integrable (g p) := triad11_readout_int (hi p s)
  have he (p) : (∫ x, g p x) = Triad11Observe f p s := (triad11_readout f p s).symm
  have hp := (hk ![a,b,c]).const_mul w
  have hq := (hk ![b,a,c]).const_mul (1-w)
  have hr := (hk ![u,v,c]).const_mul k
  have hg : Integrable G := (hp.add'' hq).sub' hr
  refine ⟨hg.const_mul _,?_⟩
  dsimp only [G,triad11SwapResidual]
  rw [integral_mul_left,integral_sub (hp.add'' hq) hr,integral_add hp hq,
    integral_mul_left,integral_mul_left,integral_mul_left,he,he,he]

end Selection
