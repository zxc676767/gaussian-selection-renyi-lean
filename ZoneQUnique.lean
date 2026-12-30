import ZoneQUniquePerm
import ZoneReference

/-! The finite condition used by the reference certificates has
exactly one strictly ordered solution. -/
noncomputable section
namespace Selection

variable {w x y : Fin 64 → ℝ}

theorem zoneQ_ordered_unique (hx : StrictMono x) (hy : StrictMono y)
    (hx' : ZoneRule x) (hy' : ZoneRule y) : x = y :=
  zoneQ_base_ordered hx hy (zoneQ_gauss hx') (zoneQ_gauss hy')

theorem zoneQ_exists_unique_ordered : ∃! x : Fin 64 → ℝ, StrictMono x ∧ ZoneRule x := by
  obtain ⟨x,hx,_,ho⟩ := zoneQ_exists_ordered
  exact ⟨x,⟨hx,ho⟩,fun _ hy => zoneQ_ordered_unique hy.1 hx hy.2 ho⟩

theorem zoneQ_base_rule : ZoneQBase w x ↔ ZoneRule x ∧ w = zoneQWeight (-1) 1 x := by
  constructor
  · intro h
    exact ⟨zoneQ_base_orthogonal h,zoneQ_base_weight h⟩
  rintro ⟨ho,rfl⟩
  exact zoneQ_gauss ho

theorem zoneQ_rule_strict (h : ZoneRule x) :
    Function.Injective x ∧ (∀ i, 0 < zoneQWeight (-1) 1 x i) ∧
      (∀ i, x i ∈ Set.Ioo (-1:ℝ) 1) :=
  ⟨zoneQ_base_injective (zoneQ_gauss h),zoneQ_base_strict (zoneQ_gauss h)⟩

theorem zoneQ_rule_permutation (h : ZoneRule x) (h' : ZoneRule y) :
    ∃! σ : Equiv.Perm (Fin 64), x = y ∘ σ ∧
      zoneQWeight (-1) 1 x = zoneQWeight (-1) 1 y ∘ σ :=
  zoneQ_base_unique_perm (zoneQ_gauss h) (zoneQ_gauss h')

theorem zoneQ_rule_sum (h : ZoneRule x) (h' : ZoneRule y) (f : ℝ → ℝ) :
    (∑ i, zoneQWeight (-1) 1 x i * f (x i)) =
      ∑ i, zoneQWeight (-1) 1 y i * f (y i) :=
  zoneQ_base_sum (zoneQ_gauss h) (zoneQ_gauss h') f

end Selection
