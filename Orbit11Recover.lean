import Orbit11Radius
import Orbit11Offset

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {p v : Fin n → ℝ} {x y z α h u d : ℝ}

namespace Orbit11Levels
variable (L : Orbit11Levels p k l m x y z)

theorem recover_first (hr : p = L.block.ray u d) : orbit11A k l m u d = x := by
  obtain ⟨i,hi⟩ := L.exists_a
  have he : i ∈ L.block.first := mem_massClass.mpr hi
  exact ((congrFun hr i).trans (L.block.vecA he)).symm.trans hi

theorem recover_last (hr : p = L.block.ray u d) : orbit11C k l m u d = z := by
  obtain ⟨i,hi⟩ := L.exists_c
  have he : i ∈ L.block.third := mem_massClass.mpr hi
  exact ((congrFun hr i).trans (L.block.vecC he)).symm.trans hi

theorem recover_middle (hl : 0 < l) (hr : p = L.block.ray u d) :
    orbit11B k l m u d = y := by
  obtain ⟨i,hi⟩ := L.exists_b hl
  have he : i ∈ L.block.second := mem_massClass.mpr hi
  exact ((congrFun hr i).trans (L.block.vecB he)).symm.trans hi

theorem at_scale (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hd : 0 < d) (hr : p = L.block.ray u d) :
    Orbit11Scale k l m α h u d := by
  have hs := (entropy_fiber_eq_power hp ha h).mp he
  have hq := congrArg (fun p : Fin n → ℝ => ∑ i, p i ^ α) hr
  exact ⟨hd,(L.block.ray_power ha u d).symm.trans (hq.symm.trans hs)⟩

theorem priced (ha : 1 < α) (hs : PriceSolution α h p v) :
    Orbit11Root k l m α h (orbit11Fraction l α x y z) ∧
    p = L.block.ray (orbit11Fraction l α x y z)
      (orbit11Radius k l m α h (orbit11Fraction l α x y z)) := by
  obtain ⟨d,hd,hr,-⟩ := L.offset_ray ha hs
  have h' := L.at_scale ha hs.law hs.level hd hr
  have H := L.fraction ha
  obtain ⟨lo,hi⟩ := H.scale_range ha h'
  have hd' := H.radius_eq ha h'
  refine ⟨⟨H,lo,hi,?_,?_⟩,by rwa [hd']⟩
  · intro hl
    rw [orbit11Fraction,if_pos hl]
  intro hl
  dsimp only [orbit11Residual]
  rw [hd',L.recover_first hr,L.recover_last hr,L.recover_middle hl hr]
  exact sub_eq_zero.mpr (L.fraction_mul ha hl.ne').symm

theorem orbit (ha : 1 < α) (hs : PriceSolution α h p v) :
    ∃ u, Orbit11Root k l m α h u ∧
      ∃ σ : Equiv.Perm (Fin n), p = orbit11Law α h u L.bound ∘ σ := by
  obtain ⟨R,hr⟩ := L.priced ha hs
  obtain ⟨σ,hσ⟩ := L.block.ray_orbit R.shape (R.scale ha).1
  exact ⟨_,R,σ,hr.trans hσ⟩

end Orbit11Levels

end Selection
