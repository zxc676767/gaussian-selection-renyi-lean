import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Right-hand convexity after removing a quadratic contribution. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem fisher_convex {F S : ℝ → ℝ} {x b : ℝ} (hp : ∀ u, 0 < F u)
    (hd : ∀ u, HasDerivAt F (F u * S u) u)
    (hs : ∀ u, x ≤ u → ∃ v, 0 ≤ v ∧ HasDerivAt S v u)
    (hb : b = 0 ∨ (b = F x ∧ 1 ≤ S x)) :
    ConvexOn ℝ (Ici x) (fun u => F u - (u-x)^2/2 * b) := by
  have hm : MonotoneOn S (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro u hu
      obtain ⟨_,_,h⟩ := hs u hu
      exact h.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,_,h⟩ := hs u (interior_subset hu)
      exact h.differentiableAt.differentiableWithinAt
    intro u hu
    obtain ⟨_,hv,h⟩ := hs u (interior_subset hu)
    exact h.deriv.symm ▸ hv
  have hlow (u : ℝ) (hu : x ≤ u) : b ≤ F u * (S u)^2 := by
    rcases hb with rfl | ⟨rfl, h1⟩
    · exact mul_nonneg (hp _).le (sq_nonneg _)
    have hS (z : ℝ) (hz : x ≤ z) : 1 ≤ S z := h1.trans (hm (left_mem_Ici) hz hz)
    have hF : MonotoneOn F (Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv]
      exact mul_nonneg (hp _).le (zero_le_one.trans (hS z (interior_subset hz)))
    exact (hF left_mem_Ici hu hu).trans
      (le_mul_of_one_le_right (hp _).le (one_le_pow₀ (hS u hu)))
  let f := fun u => F u - (u-x)^2/2 * b
  have h' (u : ℝ) : HasDerivAt f (F u*S u - (u-x)*b) u := by
    convert (hd u).sub (((((hasDerivAt_id' u).sub_const x).pow 2).div_const 2).mul_const b)
      using 1
    ring
  have h'' (u : ℝ) (hu : x ≤ u) :
      ∃ a, 0 ≤ a ∧ HasDerivAt (deriv f) a u := by
    obtain ⟨v,hv,hs'⟩ := hs u hu
    have he : deriv f = fun z => F z * S z - (z-x)*b := funext fun z => (h' z).deriv
    rw [he]
    refine ⟨_,?_,((hd u).mul hs').sub (((hasDerivAt_id' u).sub_const x).mul_const b)⟩
    linarith [hlow u hu, mul_nonneg (hp u).le hv]
  apply convexOn_of_deriv2_nonneg' (convex_Ici x) (f := f)
    (fun u _ => (h' u).differentiableAt.differentiableWithinAt)
  · intro u hu
    obtain ⟨_,_,h⟩ := h'' u hu
    exact h.differentiableAt.differentiableWithinAt
  intro u hu
  obtain ⟨a,ha,h⟩ := h'' u hu
  change 0 ≤ deriv (deriv f) u
  rw [h.deriv]
  exact ha

theorem fisher_second {f g : ℝ → ℝ} {x c : ℝ} (hc : ConvexOn ℝ (Ici x) f)
    (hd : ∀ u, HasDerivAt f (g u) u) (hg : HasDerivAt g c x) : 0 ≤ c := by
  have hm := hc.monotoneOn_deriv (fun u _ => (hd u).differentiableAt)
  rw [show deriv f = g from funext fun u => (hd u).deriv] at hm
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hu : x ≤ x+t := le_add_of_nonneg_right ht'.le
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr (hm left_mem_Ici hu hu))

end Selection

