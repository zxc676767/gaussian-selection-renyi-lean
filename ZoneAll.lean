import ZoneRatio
import ZoneProof

/-! The fixed reference controls the entire weighted comparison for
arbitrary test points, and implies the stationary classification in order
at least 1.23 when there are at least four positive labels. -/
noncomputable section
open Real Set SharpGap
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h β z : ℝ} {r : ℝ → ℝ}

theorem zone_reference_ratio (hp : Law p) (hr : MomentZoneRate r)
    (ht : ∀ y ∈ Ioo (-3:ℝ) 3, zoneTests (momentZoneG r) y)
    (hb : 0.23 ≤ β)
    (he : ∀ t, tiltEnv t * gaussianOmega t ≤ deriv (fun x => log (gaussianK p v (z+x))) t) :
    StrictMonoOn (fun t => deriv (fun x => gaussianJ p v x ^ β) (z+t) / (1-0.091*t^2/2))
      (Icc (-3:ℝ) 3) :=
  zone_ratio (gaussianJ_pos hp v) (gaussianJ_differentiable hp v) (gaussianJ_twice hp v) hb
    (fun _ hy => zone_gaussian_margin hp hr he hy (ht _ hy))

theorem zone_weighted {i j k l : Fin n} (hp : Law p) (hr : MomentZoneRate r)
    (ht : ∀ y ∈ Ioo (-3:ℝ) 3, zoneTests (momentZoneG r) y)
    (hb : 0.23 ≤ β)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hl : 0 < p l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hz : 6*z ≤ 2*v i+2*v j+v k+v l) (hab : 2*z ≤ v i+v j) :
    let Y := fun x => gaussianJ p v x ^ β
    StrictMonoOn (fun t => deriv Y (z+t) / (1-0.091*t^2/2)) (Icc (-3:ℝ) 3) ∧
    ∀ a b c : ℝ, z-3 ≤ c → a ≤ z+3 → c ≤ b → b ≤ a → c < a → (a+b+c)/3 ≤ z →
      0 < divided Y a b - divided Y b c := by
  have he := tilt_log_envelope hi hj hk hl hij hik hil hjk hjl hkl hz hab
  have hm := zone_reference_ratio hp hr ht hb he
  exact ⟨hm,fun _ _ _ hc ha hcb hba hca hs =>
    tilt_weight_gaussian (p := p) (v := v) (β := β) (κ := 0.091) (z := z) hp (by linarith) (by norm_num) (by norm_num) hm hc ha hcb hba hca hs⟩

theorem PriceSolution.two_of_zone_tests (hs : PriceSolution α h p v)
    (ha : 1.23 ≤ α) (hN : 4 ≤ (positiveSupport p).card)
    (hr : MomentZoneRate r) (ht : ∀ y ∈ Ioo (-3:ℝ) 3, zoneTests (momentZoneG r) y) :
    (positiveMasses p).card ≤ 2 := by
  apply hs.two_of_compact_test (by linarith)
  intro hv i j k hk hkj hji hbounds
  have hj := hk.trans hkj
  have hi := hj.trans hji
  have hα : 1 < α := by linarith
  have h1 := hs.ordered hα hj hji
  have h2 := hs.ordered hα hk hkj
  have hne : i ≠ j := fun e => hji.ne (congrArg p e.symm)
  have hne' : i ≠ k := fun e => (hkj.trans hji).ne (congrArg p e.symm)
  have hne'' : j ≠ k := fun e => hkj.ne (congrArg p e.symm)
  obtain ⟨l,hl,hil,hjl,hkl⟩ := tilt_spare hN i j k
  have he := tilt_triple_envelope hi hj hk hl hne hne' hil hne'' hjl hkl
    (h2.trans h1).le h2.le (hbounds l hl).1
  have hm := zone_reference_ratio hs.law hr ht (by linarith : 0.23 ≤ α-1) he
  exact tilt_weight_short (β := α-1) (κ := 0.091) (v := v) hs.law (by linarith) (by norm_num) (by norm_num) h2.le h1.le
    (h2.trans h1) (by linarith [(hv i hi).2,(hv k hk).1]) hm

end Selection
