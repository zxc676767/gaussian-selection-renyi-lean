import Run18RayLimit
import Run18CrownLimit
import Run18ValueLimit
import Run18OrdersLaws

/-! The exact phase includes both endpoint entropies. Dimension shifts in
the two limits merely avoid zero dimensions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a : ℝ}

def Orders18All (n : ℕ) [NeZero n] (a : ℝ) : Prop :=
  {p : Fin n → ℝ | Orbit11Opt true a 0 p} = range (run18Atom n) ∧
  {p : Fin n → ℝ | Orbit11Opt true a (log n) p} = {run18Flat n} ∧
  Ray18All n a

def Orders18Exact (n : ℕ) [NeZero n] (a : ℝ) : Prop :=
  {p : Fin n → ℝ | Orbit11Opt true a 0 p} = range (run18Atom n) ∧
  {p : Fin n → ℝ | Orbit11Opt true a (log n) p} = {run18Flat n} ∧
  ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h

theorem orders18_phase (hn : 2 < n) :
    1 < ray18Tau n ∧ ray18Tau n ≤ triadOrder ∧
    (∀ a : ℝ, 1 < a → (Orders18All n a ↔ ray18Tau n ≤ a)) ∧
    ∀ a : ℝ, ray18Tau n < a → Orders18Exact n a := by
  obtain ⟨hp,hu,_,hf,he⟩ := ray18_phase hn
  refine ⟨hp,hu,?_,?_⟩
  · intro a ha
    exact ⟨fun h => (hf a ha).mp h.2.2, fun h =>
      ⟨run18_zero true ha n,run18_flat true ha n,(hf a ha).mpr h⟩⟩
  intro a ha
  exact ⟨run18_zero true (hp.trans ha) n,run18_flat true (hp.trans ha) n,he a ha⟩

theorem orders18_eventual (ha : 1 < a) :
    ∀ᶠ j : ℕ in atTop, Orders18Exact (j+3) a := by
  filter_upwards [ray18_limit.eventually (gt_mem_nhds ha)] with j hj
  exact (orders18_phase (n := j+3) (by omega)).2.2.2 a hj

end Selection
