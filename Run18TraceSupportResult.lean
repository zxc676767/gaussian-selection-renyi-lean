import Run18TraceSupportOrder
import Run18TraceSupportExplicit
import Run18TraceStairResult

/-! For any two ordered entropy inputs in the compact range even the largest support at the first input is no greater than the smallest support at the second. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trsupp18_result (n : ℕ) [NeZero n] (he : 0 < ε) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∃ H : Fin (n-1) → ℝ, trstair18Cuts n ε u K H ∧
      (∀ h, centerlaw18M u h ∈ K → trsupp18Sizes n u h =
        {2+(Finset.univ.filter (fun i => H i < h)).card,
         2+(Finset.univ.filter (fun i => H i ≤ h)).card}) ∧
      (∀ x y, centerlaw18M u x ∈ K → centerlaw18M u y ∈ K → x < y →
       ∀ p q : Fin (n+1) → ℝ, Orbit11Opt false (1+u) x p → Orbit11Opt false (1+u) y q →
         (positiveSupport p).card ≤ (positiveSupport q).card) := by
  obtain ⟨δ,hd,ht⟩ := trstair18_result n he hK hk
  refine ⟨δ,hd,?_⟩
  intro u hu
  obtain ⟨H,hw,hp,_⟩ := ht u hu
  exact ⟨H,hw,fun h hh => trsupp18_explicit (hp h hh),
    fun x y hx hy hxy _ _ => trsupp18_order hxy (hp x hx) (hp y hy)⟩

end Selection
