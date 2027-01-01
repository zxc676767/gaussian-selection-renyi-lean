import Run18GroupMajor
import Run18MixTangent

/-! The truncation uses a single Gaussian profile term for the
entire leading group, with no dependence on its cardinality. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {b : ℝ}

theorem group18_cost (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (t z : ℝ) :
    gaussianWidth (mix18P b p q) ≤
      b*gaussianWidth p + (1-b)*t + b*z + clip10U z + (n:ℝ)*clip10U t := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨a,ha⟩ := mix18_price hp hr
  let d := fun i => if 0 < p i then a i-(mix18Mean r a + z) else -t
  have h₁ (i) (hi : 0 < p i) : d i = a i-(mix18Mean r a + z) := if_pos hi
  have h₂ (i) (hi : 0 < q i) : d i = -t :=
    if_neg (not_lt.mpr (mix18_other hp hd.symm hi).le)
  have hu := mix18_law hp hq (Ioo_subset_Icc_self hb)
  have hm := group18_major hp hr hu a d t z (by
    intro x i hi
    rcases (mix18_mem hp hq hb i).mp hi with h|h
    · left
      rw [h₁ i h,mix18X]
      linarith only [mix18_below hr a x h]
    exact Or.inr (h₂ i h))
  have hs : ∑ i, q i*d i = -t := by
    rw [mix18_dot hq (fun _ => 0) d t (fun i h => by rw [h₂ i h,zero_sub])]
    simp
  rw [mix18_split,mix18_dot hp _ _ _ h₁,hs] at hm
  rw [ha]
  linarith only [hm]

theorem group18_profile (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (t : ℝ) :
    gaussianWidth (mix18P b p q) ≤
      b*gaussianWidth p + (1-b)*t + bin18G b + (n:ℝ)*clip10U t := by
  obtain ⟨z,hz⟩ := bin18_inverse hb
  have he : b*(-z)+clip10U (-z) = bin18G b := by
    rw [← hz,← (mix18_tangent z (-z)).2.mpr rfl]
  have hh := group18_cost hp hq hd hb t (-z)
  linarith only [hh,he]

end Selection
