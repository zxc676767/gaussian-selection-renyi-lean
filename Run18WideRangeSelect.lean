import Run18RateScaleBase
import Mathlib.Data.Nat.Find

/-! A monotone diagonal cutoff on the positive half-line. This selection uses exact predicates over entire order intervals and makes no claim of effectiveness. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

open scoped Classical

def widerange18Cut (P : ℕ → ℝ → Prop) (u : ℝ) : ℕ :=
  Nat.findGreatest (fun d => ∀ v ∈ Ioc 0 u, P d v) ⌊u⁻¹⌋₊

theorem widerange18_mono (P : ℕ → ℝ → Prop) :
    AntitoneOn (widerange18Cut P) (Ioi 0) := by
  intro x hx y _ hxy
  unfold widerange18Cut
  exact Nat.findGreatest_mono
    (fun _ he v hv => he v ⟨hv.1,hv.2.trans hxy⟩)
    (Nat.floor_mono (by simpa only [one_div] using one_div_le_one_div_of_le (show 0 < x from hx) hxy))

theorem widerange18_top {P : ℕ → ℝ → Prop}
    (hp : ∀ d, ∀ᶠ u in 𝓝[>] (0:ℝ), P d u) :
    Tendsto (widerange18Cut P) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro d
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hp d)
  filter_upwards [Ioo_mem_nhdsGT hb,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (d:ℝ))] with u hu hi
  exact Nat.le_findGreatest (Nat.le_floor hi) (fun v hv => he ⟨hv.1,hv.2.trans hu.2.le⟩)

theorem widerange18_spec {P : ℕ → ℝ → Prop}
    (hp : ∀ d, ∀ᶠ u in 𝓝[>] (0:ℝ), P d u) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), P (widerange18Cut P u) u := by
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hp 0)
  filter_upwards [Ioo_mem_nhdsGT hb] with u hu
  have hz : (fun d => ∀ v ∈ Ioc 0 u, P d v) 0 :=
    fun v hv => he ⟨hv.1,hv.2.trans hu.2.le⟩
  exact Nat.findGreatest_spec (P:=fun d => ∀ v ∈ Ioc 0 u, P d v)
    (Nat.zero_le ⌊u⁻¹⌋₊) hz u ⟨hu.1,le_rfl⟩

end Selection
