import Run18MassListRight
import Run18MassListLeft
import Run18MassListUniform

/-! Every listed row comes from a feasible endpoint with exactly its advertised support, probabilities, and Gaussian cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}
variable {r j : ℕ} {p : Fin n → ℝ}

theorem masslist18_result (ha : 1 < α) {right : Bool} (hv : MassList18Valid n h right m) :
    (∃ k l, ∃ S : Orbit11Strip false n k 0 l h,
      k+0+l = m+1 ∧ masslist18P n right m α h = orbit11Point α h (1/2) S.1 ∧
        masslist18C right m α h = orbit11Track k 0 l α h (1/2)) ∧
      IntegrableOn (masscost18L (masscost18F m) (masslist18M right m α h)) (Ioi 0) := by
  obtain ⟨hm,hn,hu,hl⟩ := hv
  rcases hu.eq_or_lt with he|he
  · obtain ⟨hp,hc,hi⟩ := masslist18_uniform (n:=n) ha hm he right
    have S : Orbit11Strip false n (m+1) 0 0 h := by
      refine ⟨by omega,by omega,Or.inl ⟨rfl,rfl,?_⟩⟩
      simpa only [Nat.cast_add,Nat.cast_one,add_comm (m:ℝ)] using he
    exact ⟨⟨_,_,S,rfl,by simpa only [orbit11Point,if_pos rfl] using hp,
      by simpa only [orbit11Track,if_pos rfl] using hc⟩,hi⟩
  cases right
  · have hh : log m < h := hl
    have S : Orbit11Strip false n m 0 1 h := by
      refine ⟨by omega,hm,Or.inr ⟨zero_lt_one,hh,?_,by simp [Orbit11Row]⟩⟩
      simpa only [Nat.cast_one,Nat.cast_zero,add_zero,add_comm (m:ℝ) (1:ℝ)] using he
    obtain ⟨hp,hc,hi⟩ := masslist18_left ha hm hh he S.1
    exact ⟨⟨_,_,S,by omega,hp,hc⟩,hi⟩
  have hh : 0 < h := hl
  have S : Orbit11Strip false n 1 0 m h := by
    refine ⟨by omega,zero_lt_one,Or.inr ⟨hm,by simpa using hh,?_,by simp [Orbit11Row]⟩⟩
    simpa only [Nat.cast_one,Nat.cast_zero,add_zero] using he
  obtain ⟨hp,hc,hi⟩ := masslist18_right ha hm hh he S.1
  exact ⟨⟨_,_,S,by omega,hp,hc⟩,hi⟩

end Selection
