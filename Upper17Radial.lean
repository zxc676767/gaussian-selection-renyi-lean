import Upper17Integrate
import Upper17Analytic
import Upper17Balance

noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α u d : ℝ}

theorem upper17_radial (B : Orbit11Block n k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ha : 1 < α)
    (hu : u ∈ Icc (0:ℝ) 1) (hd : 0 < d) :
    0 < deriv (orbit11Power k l m α u) d := by
  let a := orbit11A k l m u
  let b := orbit11B k l m u
  let c := orbit11C k l m u
  have hA : 0 < deriv a d := by
    have he : a = fun x => upper17Eval (pg9_normal 0) (upper17Mix (k-1) l m 0 (u*x) x) := by
      funext x
      simpa only [upper17Moment,pow_zero,mul_one] using upper17_formulaA hk l m 0 u x
    rw [he]
    exact upper17_inc _ _ hm hu.1 d
  have hC : deriv c d < 0 := by
    have he : c = fun x => upper17Eval (pg9_normal 0) (upper17Mix k l (m-1) (-x) (u*x-x) 0) := by
      funext x
      simpa only [upper17Moment,pow_zero,mul_one] using upper17_formulaC hm k l 0 u x
    rw [he]
    exact upper17_dec hk _ _ hu.2 d
  have hR : AnalyticAt ℝ (fun t : ℝ => (u,t)) d := analyticAt_const.prod analyticAt_id
  have ha' : HasDerivAt a (deriv a d) d := by
    have h := (upper17_analyticA hk l m 0 (u,d)).comp (f := fun t => (u,t)) (x := d) hR
    have h' : AnalyticAt ℝ a d := by
      simpa only [Function.comp_def,upper17Moment,pow_zero,mul_one,a,orbit11A,orbit11J] using h
    exact h'.differentiableAt.hasDerivAt
  have hb : HasDerivAt b (deriv b d) d := by
    have h := (upper17_analyticB hl k m 0 (u,d)).comp (f := fun t => (u,t)) (x := d) hR
    have h' : AnalyticAt ℝ b d := by
      simpa only [Function.comp_def,upper17Moment,pow_zero,mul_one,b,orbit11B,orbit11J] using h
    exact h'.differentiableAt.hasDerivAt
  have hc : HasDerivAt c (deriv c d) d := by
    have h := (upper17_analyticC hm k l 0 (u,d)).comp (f := fun t => (u,t)) (x := d) hR
    have h' : AnalyticAt ℝ c d := by
      simpa only [Function.comp_def,upper17Moment,pow_zero,mul_one,c,orbit11C,orbit11J] using h
    exact h'.differentiableAt.hasDerivAt
  have hsum := (((ha'.const_mul (k:ℝ)).add (hb.const_mul (l:ℝ))).add
    (hc.const_mul (m:ℝ))).deriv
  have he : (fun x => k*a x + l*b x + m*c x) = fun _ => (1:ℝ) :=
    funext (B.upper17_total hk u)
  rw [he,deriv_const] at hsum
  have hpow := (((ha'.rpow_const (p := α) (Or.inr ha.le)).const_mul (k:ℝ)).add
    ((hb.rpow_const (p := α) (Or.inr ha.le)).const_mul (l:ℝ))).add
    ((hc.rpow_const (p := α) (Or.inr ha.le)).const_mul (m:ℝ))
  obtain ⟨hp,hseed⟩ := B.seed_ok hk
  have hmono : StrictMono (orbit11J k l m u d) := by
    rw [←B.score hseed]
    exact gaussianJ_strictMono hp _
  change 0 < deriv (fun x => k*(a x)^α + l*(b x)^α + m*(c x)^α) d
  rw [hpow.deriv]
  exact upper17_balance ha (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hm)
    (upper17_mass hk l m u d (-d))
    (hmono.monotone (neg_le_neg (mul_le_of_le_one_left hd.le hu.2)))
    (hmono.monotone (neg_nonpos.mpr (mul_nonneg hu.1 hd.le)))
    (hmono (neg_lt_zero.mpr hd)) hA hC hsum.symm

end Selection