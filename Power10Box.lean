import Power10Barrier

/-! Projective polynomials for the remaining compact interval of cutoffs.
Coordinates satisfy x = u/X, d = v/D, y = w/Y. Each chart is checked by
expansion in three nonnegative real variables. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def power10Verify (u X v D w Y : ℝ) : Prop :=
  let A := 1.68*D*Y-1.48*v*Y+0.46*w*D-0.51*v*w
  let B := 0.03*D*Y+0.39*v*Y+0.2*w*D-0.05*v*w
  let L := 3.65*D*Y-5.01*v*Y+1.47*w*D-1.55*v*w
  let H := X^2+0.55*u*X+0.15125*u^2
  let R := u*H+0.6975*u*(X+0.275*u)*X
  let M := (1.28*D+v)*Y+w*D
  let Z := w*X+u*Y
  let S := u^2*(A*X+B*u)*R*D^3-u*(2*A*X+3*B*u)*X^2*D^3*H-
    M*(u*D-v*X)^3*X*H-2.4*(u*D-v*X)^2*X^2*D^2*Y*H+
    L*(u*D-v*X)*X^3*D^2*H+1.675*X^4*D^4*Y*H
  0 ≤ S ∧ 0 ≤ S*(2.67*(X*Y)^3+3.35*Z*(X*Y)^2+3*Z^2*X*Y+1.8*Z^3)+
    u*(2*A*X+3*B*u)*X^5*D^3*Y^3*H-
    M*(4.635*X*D*Y+4.12*Z*D-3*M*X)*X^6*D^2*Y^2*H-
    2.4*X^7*D^4*Y^4*H

set_option maxHeartbeats 15000000
set_option maxRecDepth 4000

theorem power10_chart_00 (s t r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    power10Verify (1.5*s) (1+s) (0.3*t) (1+t) (1.06*r) (1+r) := by
  dsimp only [power10Verify]
  constructor
  · ring_nf
    positivity
  · ring_nf
    positivity

end Selection
