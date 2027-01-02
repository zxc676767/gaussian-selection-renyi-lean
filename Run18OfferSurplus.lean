import Run18OfferCdf

/-! A signed CDF difference gives the difference of the two surplus
terms, with no inclusion requirement on the supports. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem offer18_prod (hp : Law p) (hq : Law q) (v c : Fin n → ℝ) :
    Integrable (Function.uncurry (fun z =>
      dualStep (supportMax hp v z) (supportMax hq c z))) ((gaussianSpace n).prod volume) := by
  have hm {p : Fin n → ℝ} (hp : Law p) (v : Fin n → ℝ) :
      Measurable (fun z : (Fin n → ℝ) × ℝ =>
        if supportMax hp v z.1 < z.2 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt ((supportMax_meas hp v).comp measurable_fst)
      measurable_snd) measurable_const measurable_const
  apply (integrable_prod_iff ((hm hp v).sub (hm hq c)).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun z => (dualStep_integrals (supportMax hp v z) (supportMax hq c z)).1
  apply ((supportMax_integrable hq c).sub (supportMax_integrable hp v)).norm.congr
  exact ae_of_all _ fun z => (dualStep_integrals (supportMax hp v z) (supportMax hq c z)).2.2.symm

theorem offer18_surplus [NeZero n] {r s : Fin n → Fin n} (hp : Law p) (hq : Law q)
    (hr : Active p r) (hs : Active q s) (v c : Fin n → ℝ) :
    (∫ t, gaussianK p v t - gaussianK q c t) =
      faceB (gaussianSpace n) (fun i z => z i) s c -
        faceB (gaussianSpace n) (fun i z => z i) r v := by
  have he := integral_integral_swap (f := fun z =>
    dualStep (supportMax hp v z) (supportMax hq c z)) (offer18_prod hp hq v c)
  simp_rw [offer18_cdf hp hq v c,fun a b => (dualStep_integrals a b).2.1] at he
  rw [← he,integral_sub (supportMax_integrable hq c) (supportMax_integrable hp v),
    faceB_supportMax hp hr,faceB_supportMax hq hs]

end Selection
