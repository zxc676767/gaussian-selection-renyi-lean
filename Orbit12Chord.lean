import Orbit12Dual

/-! A two-point interpolation argument for comparing Rényi orders.
The sign pattern is obtained from strict convexity in x = t^(α-1).
No count of roots or Shannon asymptotic is required. -/
noncomputable section
open Real Set
namespace Selection

variable {α γ E A : ℝ}

def orbit12Chord (f : ℝ → ℝ) (a b x : ℝ) :=
  (b-a)*f x - (f b-f a)*x - (b*f a - a*f b)

theorem orbit12_chord {f : ℝ → ℝ} {a b x : ℝ}
    (hc : StrictConvexOn ℝ (Ici 0) f) (ha : 0 ≤ a) (hb : a < b) (hx : 0 ≤ x) :
    (x < a → 0 < orbit12Chord f a b x) ∧
    (a < x → x < b → orbit12Chord f a b x < 0) ∧
    (b < x → 0 < orbit12Chord f a b x) := by
  unfold orbit12Chord
  have h : 0 ≤ b := ha.trans hb.le
  refine ⟨fun hl => ?_,fun hl hu => ?_,fun hu => ?_⟩
  · linarith only [hc.secant_strict_mono_aux1 hx h hl hb]
  · linarith only [hc.secant_strict_mono_aux1 ha h hl hu]
  linarith only [hc.secant_strict_mono_aux1 ha hx hb hu]

def orbit12Interp (α γ u v b t : ℝ) := u*t^γ - v*t^α - b*t

theorem orbit12_interp (ha : 1 < α) (hg : α < γ) (hE : 0 < E) (hA : E < A) :
    ∃ u v b : ℝ, 0 < u ∧ 0 < v ∧
      StrictMonoOn (orbit12Interp α γ u v b) (Icc 0 E) ∧
      StrictAntiOn (orbit12Interp α γ u v b) (Icc E A) ∧
      StrictMonoOn (orbit12Interp α γ u v b) (Ici A) := by
  have ha' := sub_pos.mpr ha
  have hg' := ha.trans hg
  let a := E^(α-1)
  let c := A^(α-1)
  let f := fun x : ℝ => x^((γ-1)/(α-1))
  have ha0 : 0 ≤ a := rpow_nonneg hE.le _
  have hac : a < c := rpow_lt_rpow hE.le hA ha'
  have hr : 1 < (γ-1)/(α-1) := (one_lt_div ha').mpr (by linarith only [hg])
  have hf : StrictConvexOn ℝ (Ici 0) f := strictConvexOn_rpow hr
  have hfc : f a < f c := rpow_lt_rpow ha0 hac (zero_lt_one.trans hr)
  let u := (c-a)/γ
  let v := (f c - f a)/α
  let b := c*f a - a*f c
  have hα := zero_lt_one.trans ha
  have hγ := zero_lt_one.trans hg'
  refine ⟨u,v,b,div_pos (sub_pos.mpr hac) hγ,div_pos (sub_pos.mpr hfc) hα,?_⟩
  have hu : u * γ = c-a := div_mul_cancel₀ _ hγ.ne'
  have hv : v * α = f c - f a := div_mul_cancel₀ _ hα.ne'
  let F := orbit12Interp α γ u v b
  have hD (x : ℝ) := (((hasDerivAt_rpow_const (x := x) (Or.inr hg'.le)).const_mul u).sub
    ((hasDerivAt_rpow_const (x := x) (Or.inr ha.le)).const_mul v)).sub
    ((hasDerivAt_id' x).const_mul b)
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hd (x : ℝ) (hx : 0 ≤ x) : deriv F x = orbit12Chord f a c (x^(α-1)) := by
    have he : f (x^(α-1)) = x^(γ-1) := by
      unfold f
      rw [←rpow_mul hx,mul_div_cancel₀ _ ha'.ne']
    change deriv (fun t => u*t^γ - v*t^α - b*t) x = _
    rw [(hD x).deriv,orbit12Chord,he,←mul_assoc,hu,←mul_assoc,hv,mul_one]
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn ?_⟩
  · intro x hx
    rw [interior_Icc] at hx
    change 0 < deriv F x
    rw [hd x hx.1.le]
    exact (orbit12_chord hf ha0 hac (rpow_nonneg hx.1.le _)).1
      (rpow_lt_rpow hx.1.le hx.2 ha')
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 := (hE.trans hx.1).le
    change deriv F x < 0
    rw [hd x hx0]
    exact (orbit12_chord hf ha0 hac (rpow_nonneg hx0 _)).2.1
      (rpow_lt_rpow hE.le hx.1 ha') (rpow_lt_rpow hx0 hx.2 ha')
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  have hx0 := (hE.trans (hA.trans hx)).le
  change 0 < deriv F x
  rw [hd x hx0]
  exact (orbit12_chord hf ha0 hac (rpow_nonneg hx0 _)).2.2
    (rpow_lt_rpow (hE.trans hA).le hx ha')

end Selection
