import Upper17Formula
import Upper17Law

noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} {α h : ℝ}

theorem upper17_analyticA (h : 0 < k) (l m r : ℕ) (z : Upper17Plane) :
    AnalyticAt ℝ (fun y : Upper17Plane => upper17Moment k l m r y.1 y.2 0) z := by
  have hu : AnalyticAt ℝ (fun y : Upper17Plane => y.1*y.2) z :=
    analyticAt_fst.mul analyticAt_snd
  have hd : AnalyticAt ℝ (fun y : Upper17Plane => y.2) z := analyticAt_snd
  have h₀ : AnalyticAt ℝ (fun _ : Upper17Plane => (0:ℝ)) z := analyticAt_const
  simp_rw [upper17_formulaA h]
  exact ((upper17Eval (pg9_normal r)).analyticAt _).comp
    (upper17_mix_analytic _ _ _ h₀ hu hd)

theorem upper17_analyticB (h : 0 < l) (k m r : ℕ) (z : Upper17Plane) :
    AnalyticAt ℝ (fun y : Upper17Plane => upper17Moment k l m r y.1 y.2 (-(y.1*y.2))) z := by
  have hu : AnalyticAt ℝ (fun y : Upper17Plane => y.1*y.2) z :=
    analyticAt_fst.mul analyticAt_snd
  have hd : AnalyticAt ℝ (fun y : Upper17Plane => y.2) z := analyticAt_snd
  have h₀ : AnalyticAt ℝ (fun _ : Upper17Plane => (0:ℝ)) z := analyticAt_const
  simp_rw [upper17_formulaB h]
  exact ((upper17Eval (pg9_normal r)).analyticAt _).comp
    (upper17_mix_analytic _ _ _ hu.neg h₀ (hd.sub hu))

theorem upper17_analyticC (h : 0 < m) (k l r : ℕ) (z : Upper17Plane) :
    AnalyticAt ℝ (fun y : Upper17Plane => upper17Moment k l m r y.1 y.2 (-y.2)) z := by
  have hu : AnalyticAt ℝ (fun y : Upper17Plane => y.1*y.2) z :=
    analyticAt_fst.mul analyticAt_snd
  have hd : AnalyticAt ℝ (fun y : Upper17Plane => y.2) z := analyticAt_snd
  have h₀ : AnalyticAt ℝ (fun _ : Upper17Plane => (0:ℝ)) z := analyticAt_const
  simp_rw [upper17_formulaC h]
  exact ((upper17Eval (pg9_normal r)).analyticAt _).comp
    (upper17_mix_analytic _ _ _ hd.neg (hu.sub hd) h₀)

theorem upper17_analyticP (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (α : ℝ) (z : Upper17Plane) : AnalyticAt ℝ (upper17P k l m α) z := by
  have hA : AnalyticAt ℝ (fun y : Upper17Plane => orbit11A k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11A,orbit11J] using
      upper17_analyticA hk l m 0 z
  have hA' := (upper17_rpow (upper17_mass hk l m z.1 z.2 0) α).comp
    (f := fun y : Upper17Plane => orbit11A k l m y.1 y.2) (x := z) hA
  have hB : AnalyticAt ℝ (fun y : Upper17Plane => orbit11B k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11B,orbit11J] using
      upper17_analyticB hl k m 0 z
  have hB' := (upper17_rpow (upper17_mass hk l m z.1 z.2 (-(z.1*z.2))) α).comp
    (f := fun y : Upper17Plane => orbit11B k l m y.1 y.2) (x := z) hB
  have hC : AnalyticAt ℝ (fun y : Upper17Plane => orbit11C k l m y.1 y.2) z := by
    simpa only [upper17Moment,pow_zero,mul_one,orbit11C,orbit11J] using
      upper17_analyticC hm k l 0 z
  have hC' := (upper17_rpow (upper17_mass hk l m z.1 z.2 (-z.2)) α).comp
    (f := fun y : Upper17Plane => orbit11C k l m y.1 y.2) (x := z) hC
  exact (((analyticAt_const (v := (k:ℝ))).mul hA').add
    ((analyticAt_const (v := (l:ℝ))).mul hB')).add ((analyticAt_const (v := (m:ℝ))).mul hC')

variable [NeZero n]

theorem upper17_analyticW (B : Orbit11Block n k l m) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (z : Upper17Plane) : AnalyticAt ℝ (upper17W B) z := by
  have h := (((analyticAt_const (v := (k:ℝ))).mul (upper17_analyticA hk l m 1 z)).add
    ((analyticAt_const (v := (l:ℝ))).mul (upper17_analyticB hl k m 1 z))).add
       ((analyticAt_const (v := (m:ℝ))).mul (upper17_analyticC hm k l 1 z))
  unfold upper17W
  simp_rw [B.upper17_sum hk]
  simpa only [upper17Moment,pow_one,orbit11Weight] using h

end Selection