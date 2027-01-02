import Run18TraceSupportSizes
import Run18TraceStairOrder
import Run18TraceStairProfile

/-! Compare the actual support cardinalities of any two minimizing laws, without any tie-breaking convention. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trsupp18_bound {H : Fin (n-1) → ℝ} (ht : trstair18Profile n u h H)
    (hp : Orbit11Opt false (1+u) h p) :
    1+(trrank18Rows H h).1 ≤ (positiveSupport p).card ∧
      (positiveSupport p).card ≤ 1+(trrank18Rows H h).2 := by
  have hm : (positiveSupport p).card ∈ trsupp18Sizes n u h := ⟨p,hp,rfl⟩
  rw [trsupp18_sizes ht.1,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  have hs := ht.1.2.2
  rcases hs with ⟨he,_⟩|⟨he,_⟩ <;> omega

theorem trsupp18_order {q : Fin (n+1) → ℝ} {H : Fin (n-1) → ℝ} (hxy : x < y)
    (hx : trstair18Profile n u x H) (hy : trstair18Profile n u y H)
    (hp : Orbit11Opt false (1+u) x p) (hq : Orbit11Opt false (1+u) y q) :
    (positiveSupport p).card ≤ (positiveSupport q).card :=
  (trsupp18_bound hx hp).2.trans
    ((add_le_add (le_refl (1:ℕ)) (trstair18_order H hxy)).trans (trsupp18_bound hy hq).1)

end Selection
