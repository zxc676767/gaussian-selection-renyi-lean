import ZoneQUniqueCore

/-! The reference formula is invariant under a common permutation of
the nodes and the weights. This is the only freedom in an exact rule. -/
noncomputable section
open Polynomial
namespace Selection

variable {w x v y : Fin 64 → ℝ}

theorem zoneQ_base_perm (h : ZoneQBase w x) (σ : Equiv.Perm (Fin 64)) :
    ZoneQBase (w ∘ σ) (x ∘ σ) := by
  refine ⟨fun i => h.1 (σ i),fun i => h.2.1 (σ i),?_⟩
  intro P hp
  exact (Equiv.sum_comp σ (fun i => w i * P.eval (x i))).trans (h.2.2 P hp)

theorem zoneQ_base_permutation (h : ZoneQBase w x) (h' : ZoneQBase v y) :
    ∃ σ : Equiv.Perm (Fin 64), x = y ∘ σ ∧ w = v ∘ σ := by
  choose f hf using zoneQ_base_entry h h'
  have hi : Function.Injective f := by
    intro i j e
    apply zoneQ_base_injective h
    rw [hf i,hf j,e]
  let σ := Equiv.ofBijective f hi.bijective_of_finite
  have hx : x = y ∘ σ := funext hf
  refine ⟨σ,hx,?_⟩
  rw [zoneQ_base_weight h,hx]
  exact (zoneQ_base_weight (zoneQ_base_perm h' σ)).symm

theorem zoneQ_base_unique_perm (h : ZoneQBase w x) (h' : ZoneQBase v y) :
    ∃! σ : Equiv.Perm (Fin 64), x = y ∘ σ ∧ w = v ∘ σ := by
  obtain ⟨σ,hx,hw⟩ := zoneQ_base_permutation h h'
  refine ⟨σ,⟨hx,hw⟩,?_⟩
  intro τ ht
  apply Equiv.ext
  intro i
  apply zoneQ_base_injective h'
  exact congrFun (ht.1.symm.trans hx) i

theorem zoneQ_base_sum (h : ZoneQBase w x) (h' : ZoneQBase v y) (f : ℝ → ℝ) :
    (∑ i, w i * f (x i)) = ∑ j, v j * f (y j) := by
  obtain ⟨σ,hx,hw⟩ := zoneQ_base_permutation h h'
  rw [hx,hw]
  exact Equiv.sum_comp σ (fun i => v i * f (y i))

theorem zoneQ_base_strict (h : ZoneQBase w x) :
    (∀ i, 0 < w i) ∧ (∀ i, x i ∈ Set.Ioo (-1:ℝ) 1) := by
  obtain ⟨v,y,_,hy,_,hv⟩ := zoneQ_exists_strict
  obtain ⟨σ,hx,_⟩ := zoneQ_base_permutation h hv
  refine ⟨zoneQ_base_pos h,?_⟩
  rw [hx]
  exact fun i => hy (σ i)

end Selection
