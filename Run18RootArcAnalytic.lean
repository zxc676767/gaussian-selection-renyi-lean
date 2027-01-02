import Upper17Smooth

/-! The unscaled residual is analytic on the entire parameter plane, including the two coincident-group boundaries. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def rootarc18F (k l m : ℕ) (α : ℝ) (z : Upper17Plane) :=
  let a := orbit11A k l m z.1 z.2 ^ (α-1)
  let b := orbit11B k l m z.1 z.2 ^ (α-1)
  let c := orbit11C k l m z.1 z.2 ^ (α-1)
  a-b-z.1*(a-c)

theorem rootarc18_analytic (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (α : ℝ) (z : Upper17Plane) : AnalyticAt ℝ (rootarc18F k l m α) z := by
  have hA : AnalyticAt ℝ (fun y : Upper17Plane => orbit11A k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11A,orbit11J] using
      upper17_analyticA hk l m 0 z
  have hA' := (upper17_rpow (upper17_mass hk l m z.1 z.2 0) (α-1)).comp
    (f := fun y : Upper17Plane => orbit11A k l m y.1 y.2) (x := z) hA
  have hB : AnalyticAt ℝ (fun y : Upper17Plane => orbit11B k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11B,orbit11J] using
      upper17_analyticB hl k m 0 z
  have hB' := (upper17_rpow (upper17_mass hk l m z.1 z.2 (-(z.1*z.2))) (α-1)).comp
    (f := fun y : Upper17Plane => orbit11B k l m y.1 y.2) (x := z) hB
  have hC : AnalyticAt ℝ (fun y : Upper17Plane => orbit11C k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11C,orbit11J] using
      upper17_analyticC hm k l 0 z
  have hC' := (upper17_rpow (upper17_mass hk l m z.1 z.2 (-z.2)) (α-1)).comp
    (f := fun y : Upper17Plane => orbit11C k l m y.1 y.2) (x := z) hC
  exact (hA'.sub hB').sub (analyticAt_fst.mul (hA'.sub hC'))

end Selection
