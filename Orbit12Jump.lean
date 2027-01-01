import Orbit12Unique

/-! Direct support changes in the width variable, including at an
exceptional order. The count uses extended cardinality so that the
comparison does not need a separate finiteness theorem. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n d r k : ℕ} [NeZero n] [NeZero d] {α w : ℝ}

def orbit12Turns (n : ℕ) [NeZero n] (α : ℝ) (r k : ℕ) : Set ℝ :=
  {w | 0 < w ∧ r ≠ k ∧ (∀ᶠ v in 𝓝[<] w, Orbit12Single n α v r) ∧
    (∀ᶠ v in 𝓝[>] w, Orbit12Single n α v k)}

theorem orbit12_turn_subset (ha : 1 < α) (hd : d ≤ n) (hr : r ≤ d) (hk : k ≤ d) :
    orbit12Turns n α r k ⊆ orbit12Turns d α r k := by
  rintro w ⟨hw,hne,h1,h2⟩
  exact ⟨hw,hne,h1.mono (fun _ hv => hv.restrict ha hd hr),
    h2.mono (fun _ hv => hv.restrict ha hd hk)⟩

theorem orbit12_turn_count (ha : 1 < α) (hd : d ≤ n) (hr : r ≤ d) (hk : k ≤ d) :
    (orbit12Turns n α r k).encard ≤ (orbit12Turns d α r k).encard :=
  Set.encard_mono (orbit12_turn_subset ha hd hr hk)

def Orbit12Test (n : ℕ) [NeZero n] (α w : ℝ) (k : ℕ) :=
  w ≤ orbit11UniformWidth (k+1) ∧ orbit12Cut n (k+1) w < α ∧
      (orbit11UniformWidth k < w ∨ α < orbit12Cut (k+1) k w)

theorem orbit12_turn_rule (ha : 1 < α) (hr : 0 < r) (hk : 0 < k)
    (hrn : r+1 ≤ n) (hkn : k+1 ≤ n) (hne : r ≠ k) (hw : 0 < w) :
    w ∈ orbit12Turns n α (r+1) (k+1) ↔
      (∀ᶠ v in 𝓝[<] w, Orbit12Test n α v r) ∧
      (∀ᶠ v in 𝓝[>] w, Orbit12Test n α v k) := by
  have he : r+1 ≠ k+1 := by omega
  rw [orbit12Turns,mem_setOf_eq,and_iff_right hw,and_iff_right he]
  have hpos : ∀ᶠ v in 𝓝 w, 0 < v := lt_mem_nhds hw
  exact and_congr
    (eventually_congr ((hpos.filter_mono nhdsWithin_le_nhds).mono
      fun _ hv => orbit12_single_rule ha hr hrn hv.le))
    (eventually_congr ((hpos.filter_mono nhdsWithin_le_nhds).mono
      fun _ hv => orbit12_single_rule ha hk hkn hv.le))

end Selection
