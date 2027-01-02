import Run18TraceBase

/-! A scaled power correction to the entropy summand. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def trace18F (ψ : ℝ → ℝ) (a c x : ℝ) := ψ x + c*x^a

variable {ψ : ℝ → ℝ} {x : ℝ}

theorem trace18_first (hs : Trace18 ψ) (hx : x ∈ Ioo (0:ℝ) 1) (a c : ℝ) :
    deriv (trace18F ψ a c) x = deriv ψ x + c*(a*x^(a-1)) :=
  ((hs.first x hx).hasDerivAt.add
    ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.1.ne')).const_mul c)).deriv

theorem trace18_second (hs : Trace18 ψ) (hx : x ∈ Ioo (0:ℝ) 1) (a c : ℝ) :
    x * deriv (deriv (trace18F ψ a c)) x =
    c * (a*(a-1)*x^(a-1)) - (-x * deriv (deriv ψ) x) := by
  have he := (hs.second x hx).hasDerivAt.add
    (((Real.hasDerivAt_rpow_const (p := a-1) (Or.inl hx.1.ne')).const_mul a).const_mul c)
  have hd : deriv (trace18F ψ a c) =ᶠ[𝓝 x] fun y => deriv ψ y + c*(a*y^(a-1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact trace18_first hs hy a c
  rw [(he.congr_of_eventuallyEq hd).deriv]
  have hm := Real.rpow_add_one hx.1.ne' (a-1-1)
  rw [sub_add_cancel] at hm
  rw [hm]
  ring

theorem trace18_cont (hs : Trace18 ψ) {a : ℝ} (ha : 1 < a) (c : ℝ) :
    ContinuousOn (trace18F ψ a c) (Icc 0 1) :=
  hs.cont.add (continuousOn_const.mul
    (Real.continuous_rpow_const (zero_le_one.trans ha.le)).continuousOn)

end Selection
