import Orbit11Two
import Inter11Class

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {α h a b : ℝ} {n : ℕ} [NeZero n]

theorem sweep11_row (ha : 1 < α) (hu : α ≤ 1.25) (he : Orbit11Exception n α h) :
    3 ≤ n ∧ ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ Orbit11Pattern p 1 1 1 := by
  obtain ⟨l,hl,hn,p,hp,hpat⟩ := (orbit11_exception_iff ha).mp he
  have hc := hpat.size
  have hl' : l = 1 := by
    by_contra hh
    obtain ⟨hp',he',hm⟩ := hp
    have h2 := (gaussian_inter11_min_two ha hu hp' he' (Or.inr (Or.inl (by omega))) hm).1
    rw [hpat.three hl] at h2
    omega
  subst l
  exact ⟨hn,p,hp,hpat⟩

theorem sweep11_competes (ha : 1 < α) (hu : α ≤ 1.25) :
    Orbit11Obstacle α h ↔ Orbit11Competition 1 α h := by
  refine ⟨?_,fun hc => hc.obstacle ha⟩
  rintro ⟨n,hn,he⟩
  letI := hn
  obtain ⟨ht,hp⟩ := sweep11_row ha hu he
  exact orbit11_row_competes ha (by decide) ht hp

theorem sweep11_transfer (ha : 1 < α) (hu : α ≤ 1.25) :
    Orbit11Obstacle α h ↔ Orbit11Exception 3 α h := by
  refine ⟨?_,fun hc => ⟨3,inferInstance,hc⟩⟩
  rintro ⟨n,hn,he⟩
  letI := hn
  obtain ⟨ht,hp⟩ := sweep11_row ha hu he
  exact (orbit11_exception_iff ha).mpr
    ⟨1,by decide,le_rfl,orbit11_min_row_transfer ha le_rfl ht hp⟩

def sweep11Total (a b : ℝ) :=
  orbit11Cell 1 1 false a b + orbit11Cell 1 2 true a b + orbit11Cell 1 2 false a b

theorem sweep11_positive (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 1.25) :
    0 < sweep11Total a b ↔ ∃ α ∈ Icc a b, ∃ h, Orbit11Obstacle α h := by
  have he : 0 < sweep11Total a b ↔ Orbit11Sweep 1 a b := by
    rw [orbit11_sweep_one]
    unfold sweep11Total
    have h1 := orbit11_cell_nonneg 1 1 false a b
    have h2 := orbit11_cell_nonneg 1 2 true a b
    have h3 := orbit11_cell_nonneg 1 2 false a b
    constructor
    · intro h
      by_contra! bad
      linarith only [h,bad.1,bad.2.1,bad.2.2]
    rintro (h|h|h) <;> linarith
  rw [he,orbit11_sweep (by decide) ha hab]
  exact exists_congr (fun _ => and_congr_right (fun h => exists_congr (fun _ =>
    (sweep11_competes (ha.trans_le h.1) (h.2.trans hb)).symm)))

theorem sweep11_cut (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 1.25)
    (hl : Orbit11TwoOn (Ioo 1 a)) (hr : Orbit11TwoOn (Ioi b)) :
    Orbit11TwoOn (Ioi 1) ↔ sweep11Total a b = 0 := by
  rw [orbit11_two_no_obstacle] at hl hr ⊢
  constructor
  · intro h
    have ht := orbit11_cell_nonneg 1 1 false a b
    have hu := orbit11_cell_nonneg 1 2 true a b
    have hv := orbit11_cell_nonneg 1 2 false a b
    apply le_antisymm _ (by unfold sweep11Total;linarith only [ht,hu,hv])
    by_contra! hpos
    obtain ⟨α,hα,hx⟩ := (sweep11_positive ha hab hb).mp hpos
    exact h ⟨α,ha.trans_le hα.1,hx⟩
  rintro h ⟨α,hα,hx⟩
  have ha' : a ≤ α := le_of_not_gt (fun hh => hl ⟨α,⟨hα,hh⟩,hx⟩)
  have hb' : α ≤ b := le_of_not_gt (fun hh => hr ⟨α,hh,hx⟩)
  exact ((sweep11_positive ha hab hb).mpr ⟨α,⟨ha',hb'⟩,hx⟩).ne h.symm

end Selection
