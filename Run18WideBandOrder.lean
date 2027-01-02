import Run18WideAllResult
import Run18WideEventResult

/-! Strict and weak counts give a comparison for any two distinct entropies, including the endpoints of ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideband18_order {d k j : ℕ} (hxy : x < y)
    (hx : k ∈ ratewindow18Set d u x) (hy : j ∈ ratewindow18Set d u y) : k ≤ j := by
  let H := ratewindow18H d u
  have hc {s t : Fin (d-1) → Prop} [DecidablePred s] [DecidablePred t]
      (he : ∀ i, s i → t i) :
      (Finset.univ.filter s).card ≤ (Finset.univ.filter t).card := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i (Finset.mem_filter.mp hi).2⟩
  have hl := hc (s:=fun i => H i < x) (t:=fun i => H i ≤ x) fun _ hi => hi.le
  have hr := hc (s:=fun i => H i < y) (t:=fun i => H i ≤ y) fun _ hi => hi.le
  have hm := hc (s:=fun i => H i ≤ x) (t:=fun i => H i < y) fun _ hi => hi.trans_lt hxy
  simp only [ratewindow18Set,mem_insert_iff,mem_singleton_iff] at hx hy
  dsimp only [H] at hl hr hm
  omega

end Selection
