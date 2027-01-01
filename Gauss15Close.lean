import Gauss15Jets
import Gauss15Ratio
import Gauss15Mass
import Tube15Apply

noncomputable section
namespace Selection

theorem gauss15_estimates (h : Gauss15Ratio) (d : Bool) {a b : ℂ} (hz : Gauss15Zone a b) :
    ‖gauss15U (node12Order d) a b‖ ≤ 1.3 ∧ ‖gauss15G a b‖ ≤ 25 ∧
      ‖gauss15V (node12Order d) a b‖ ≤ 215 := by
  have ht : 0 ≤ node12Order d ∧ node12Order d ≤ 1/4 := by
    cases d <;> norm_num [node12Order]
  have hu := gauss15_u_bound d (gauss15_safe h.nonzero hz) (gauss15_upper hz)
  have hg : ‖gauss15G a b‖ ≤ 1 := gauss15_edge_bound (gauss15_opposite hz)
  exact ⟨hu,hg.trans (by norm_num),gauss15_v_bound h hz ht.1 ht.2 hu⟩

theorem gauss15_three_estimates {a b c x y z u v w : ℂ}
    (h1 : ‖a‖ ≤ 1.3 ∧ ‖x‖ ≤ 25 ∧ ‖u‖ ≤ 215)
    (h2 : ‖b‖ ≤ 1.3 ∧ ‖y‖ ≤ 25 ∧ ‖v‖ ≤ 215)
    (h3 : ‖c‖ ≤ 1.3 ∧ ‖z‖ ≤ 25 ∧ ‖w‖ ≤ 215) :
    (Disk12Data.mk ![a,b,c] ![x,y,z] ![u,v,w]).bounded := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · fin_cases i
    · exact h1.1
    · exact h2.1
    exact h3.1
  · fin_cases i
    · exact h1.2.1
    · exact h2.2.1
    exact h3.2.1
  fin_cases i
  · exact h1.2.2
  · exact h2.2.2
  exact h3.2.2

theorem gauss15_bounded (h : Gauss15Ratio) (d : Bool) {p : Space15} (hp : p ∈ tube15) :
    (gauss15Pack (node12Order d) p).bounded := by
  obtain ⟨ha,hb,hc⟩ := gauss15_zones hp
  exact gauss15_three_estimates (gauss15_estimates h d ha) (gauss15_estimates h d hb)
    (gauss15_estimates h d hc)

theorem gauss15_analytic (h : Gauss15Ratio) : Node12Analytic := by
  intro d
  apply (gauss15_jets (node12Order d) h.nonzero).chart tube15_cover
    (gauss15_entries _ h.nonzero).numerator
  · exact fun _ hp => gauss15_bounded h d hp
  intro x _ y _ hn
  change disk12HN x y (gauss15Pack (node12Order d) (x,y)) = _
  rw [gauss15_trace]
  exact trace15_clear _ hn

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gauss15_minimum (hr : Gauss15Ratio) (hc : Node12Rounding)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 :=
  node12_minimum (gauss15_analytic hr) hc ha hp he hm

theorem gauss15_support (hr : Gauss15Ratio) (hc : Node12Rounding)
    (ha : 1 < α) {r : ℕ} :
    List12Best n α h r ↔
      ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r :=
  node12_support (gauss15_analytic hr) hc ha

end Selection