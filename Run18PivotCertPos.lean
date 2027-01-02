import Run18PivotCertBase
import Mathlib.LinearAlgebra.Pi

/-! A positive pivot contributes one positive coordinate. An invertible reindexing separates the new coordinate from the old ones. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

theorem pivotcert18_pos (hb : PivotForm18Sym B) (hv : 0 < B v v)
    (hc : PivotCert18 (pivotform18Next B v) m) : PivotCert18 B (m+1) := by
  obtain ⟨⟨F,hF⟩,⟨E,hE⟩⟩ := hc
  let L : (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (m+1) → ℝ) :=
    Fin.consLinearEquiv ℝ (fun _ : Fin m.succ => ℝ)
  let G : (ℝ × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
    (LinearMap.fst ℝ ℝ (Fin m → ℝ)).smulRight v +
      (pivotform18P B v).comp (F.comp (LinearMap.snd ℝ ℝ (Fin m → ℝ)))
  refine ⟨⟨G.comp L.symm.toLinearMap,?_⟩,⟨L.toLinearMap.comp ((B v).prod E),?_⟩⟩
  · intro w hw
    obtain ⟨⟨t,y⟩,rfl⟩ := L.surjective w
    have he : (G.comp L.symm.toLinearMap) (L (t,y)) = G (t,y) :=
      congrArg G (L.symm_apply_apply _)
    rw [he]
    change 0 < B (t • v + pivotform18P B v (F y)) (t • v + pivotform18P B v (F y))
    rw [pivotform18_square hb hv.ne']
    by_cases hy : y = 0
    · subst y
      have ht : t ≠ 0 := by
        intro h
        subst t
        exact hw (map_zero L)
      rw [map_zero,map_zero,add_zero]
      exact mul_pos hv (sq_pos_of_ne_zero ht)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hv.le (sq_nonneg _)) (hF y hy)
  intro x hx
  have he : (B v x,E x) = (0 : ℝ × (Fin m → ℝ)) :=
    L.injective (hx.trans (map_zero L).symm)
  have ht : B v x = 0 := congrArg Prod.fst he
  have hy : E x = 0 := congrArg Prod.snd he
  rw [pivotform18_split hb hv.ne',ht,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
  exact hE x hy

end Selection
