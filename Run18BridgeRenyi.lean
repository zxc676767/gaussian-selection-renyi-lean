import Run18BridgeOpt
import Orbit12Profile

/-! The sharp selection statement and the full set of optimizing laws,
including both endpoint entropies. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem bridge18_renyi {n : ℕ} [NeZero n] {D a h : ℝ} (hd : 0 < D) (ha : 1 < a)
    (hh : h ∈ Icc 0 (log n)) :
    let v := bridge18Scale D * orbit11Answer true n a h
    IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ entropy a p = h}) v ∧
      ∀ p : Fin n → ℝ,
        (entropy a p = h ∧ Bridge18Feasible D p v) ↔ Orbit11Opt true a h p := by
  intro v
  let S := {p : Fin n → ℝ | Law p ∧ entropy a p = h}
  obtain ⟨q,hq⟩ := orbit12_achieved true ha hh
  have hm : IsMaxOn gaussianWidth S q := by simpa only [if_true] using hq.2.2
  have he := hq.width12 ha
  have hw : IsGreatest (gaussianWidth '' S) (orbit11Answer true n a h) := by
    refine ⟨⟨q,⟨hq.1,hq.2.1⟩,he.symm⟩,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (show gaussianWidth r ≤ gaussianWidth q from hm hr).trans_eq he.symm
  obtain ⟨hv,hopt⟩ := bridge18_opt hd (fun _ hp => hp.1) hw
  refine ⟨hv,?_⟩
  intro p
  simp only [Orbit11Opt,if_true]
  constructor
  · rintro ⟨hhp,hp⟩
    have hl := bridge18_law hp
    exact ⟨hl,hhp,(hopt p ⟨hl,hhp⟩).mp hp⟩
  · rintro ⟨hl,hhp,hp⟩
    exact ⟨hhp,(hopt p ⟨hl,hhp⟩).mpr hp⟩

end Selection
