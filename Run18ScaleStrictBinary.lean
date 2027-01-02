import Run18ScaleSmoothProb
import Upper17Radial

/-! The two-block ray has strictly positive power derivative at every positive radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem scalestrict18_binary [NeZero n] (B : Orbit11Block n k 0 m)
    (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hu : u ∈ Icc (0:ℝ) 1) (hd : 0 < d) :
    0 < deriv (orbit11Power k 0 m α u) d := by
  let a := orbit11A k 0 m u
  let c := orbit11C k 0 m u
  have hA : 0 < deriv a d := by
    unfold a
    rw [scalesmooth18_a hk]
    unfold scalemix18P
    simp only [zero_mul,one_mul]
    exact upper17_inc _ _ hm hu.1 d
  have hC : deriv c d < 0 := by
    unfold c
    rw [scalesmooth18_c hm]
    unfold scalemix18P
    simp only [zero_mul,neg_mul,sub_mul,one_mul]
    exact upper17_dec hk _ _ hu.2 d
  have hp : HasDerivAt a (deriv a d) d := by
    unfold a
    rw [scalesmooth18_a hk]
    exact (scalemix18_analytic _ _ _ _ _ _ _).differentiableAt.hasDerivAt
  have hr : HasDerivAt c (deriv c d) d := by
    unfold c
    rw [scalesmooth18_c hm]
    exact (scalemix18_analytic _ _ _ _ _ _ _).differentiableAt.hasDerivAt
  have he : (fun x => k*a x + m*c x) = fun _ => (1:ℝ) := by
    funext x
    simpa only [Nat.cast_zero,zero_mul,add_zero] using B.upper17_total hk u x
  have hsum := ((hp.const_mul (k:ℝ)).add (hr.const_mul (m:ℝ))).deriv
  rw [he,deriv_const] at hsum
  have hpow := ((hp.rpow_const (p := α) (Or.inr ha.le)).const_mul (k:ℝ)).add
    ((hr.rpow_const (p := α) (Or.inr ha.le)).const_mul (m:ℝ))
  obtain ⟨h,hseed⟩ := B.seed_ok hk
  have hmono : StrictMono (orbit11J k 0 m u d) := by
    rw [←B.score hseed]
    exact gaussianJ_strictMono h _
  have hca : c d < a d := hmono (neg_lt_zero.mpr hd)
  have hb := upper17_balance (l := 0) (B := 0) ha (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hm)
    (upper17_mass hk 0 m u d (-d)) hca.le le_rfl hca hA hC (by simpa using hsum.symm)
  unfold orbit11Power
  simp only [Nat.cast_zero,zero_mul,add_zero]
  change 0 < deriv (fun x => k*(a x)^α + m*(c x)^α) d
  rw [hpow.deriv]
  simpa only [zero_mul,add_zero] using hb

end Selection
