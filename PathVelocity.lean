import PathScalar

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem pair_velocity {a b f : ℝ → ℝ} {α x y X Y A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (ha : 1 < α) (ha0 : a 0 = x) (hb0 : b 0 = y)
    (had : HasDerivAt a A 0) (hbd : HasDerivAt b B 0)
    (hfd : HasDerivAt f (α*x^(α-1)*X + α*y^(α-1)*Y) 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), a t+b t = x+y+t*(X+Y) ∧ (a t)^α+(b t)^α = f t) :
    A = X ∧ B = Y := by
  have hlin : HasDerivAt (fun t => x+y+t*(X+Y)) (X+Y) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (X+Y)).const_add (x+y)
  have he := (had.add hbd).unique (hlin.congr_of_eventuallyEq
    (show (fun t => a t+b t) =ᶠ[𝓝 0] (fun t => x+y+t*(X+Y)) from hs.mono fun _ h => h.1))
  have hd := ((had.rpow_const (Or.inr ha.le)).add (hbd.rpow_const (Or.inr ha.le))).unique
    (hfd.congr_of_eventuallyEq (show (fun t => (a t)^α+(b t)^α) =ᶠ[𝓝 0] f from
      hs.mono fun _ h => h.2))
  rw [ha0,hb0] at hd
  have hneq : x^(α-1) ≠ y^(α-1) :=
    fun h => hne ((rpow_left_inj hx.le hy.le (by linarith : α-1 ≠ 0)).mp h)
  have hA : A = X := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (show α ≠ 0 by linarith) (sub_ne_zero.mpr hneq))
    linarith only [hd,congrArg ((α*y^(α-1))*·) he]
  exact ⟨hA,by linarith⟩

end Selection
