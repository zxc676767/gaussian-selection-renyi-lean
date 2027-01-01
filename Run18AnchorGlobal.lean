import Run18AnchorContact
import Run18AnchorPeak
import Run18TerminalGlobal

/-! An exact criterion for the largest common interval, involving
only the order of low values, terminal contacts and peak heights.
No order parameter remains in the checks. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {t : ℝ}

theorem anchor18_uniform (ht : 0 ≤ t) :
    t ≤ terminal18B ↔ ∀ n ≥ 2, Anchor18Diagram n (1+t) := by
  constructor
  · intro hu n hn
    apply (anchor18_diagram hn).mp
    rintro a ⟨h₁,h₂⟩
    have hb := sub_pos.mpr h₁
    have h := terminal18_global.1.1.2 (a-1) ⟨hb,by linarith only [hu,h₂]⟩
    rw [← show 1+(a-1) = a by ring]
    exact (anchor18_prefix hb).mp (fun i hi => h i hi.1) n ⟨hn,le_rfl⟩
  intro h
  apply terminal18_global.1.2
  refine ⟨ht,?_⟩
  rintro b ⟨hb,hb'⟩ n hn
  have hh : 1+b ∈ Ioo (1:ℝ) (1+t) := ⟨by linarith only [hb],by linarith only [hb']⟩
  exact (anchor18_prefix hb).mpr
    (fun i hi => (anchor18_diagram hi.1).mpr (h i hi.1) _ hh) n ⟨hn,le_rfl⟩

theorem anchor18_upper (hn : 2 ≤ n) (hp : Anchor18Block n) :
    terminal18B ≤ envelope18Peak n := by
  have h := (anchor18_uniform terminal18_global.1.1.1).mp le_rfl n hn
  linarith only [h.2.2 hp]

theorem anchor18_sharp (hn : 2 ≤ n) (hp : Anchor18Block n) :
    terminal18B = envelope18Peak n ↔
      ∀ j ≥ 2, Anchor18Diagram j (1+envelope18Peak n) := by
  rw [← anchor18_uniform (envelope18_positive hn).le]
  exact ⟨fun he => he.ge,le_antisymm (anchor18_upper hn hp)⟩

end Selection
