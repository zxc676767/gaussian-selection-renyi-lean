import Run18MassListLeft
import Run18MassListRight
import Run18MassListUniform

/-! Every endpoint from the unrestricted minimum theorem is represented by the displayed mass and cost integrals. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}

theorem massbridge18_back (ha : 1 < α) (hh : 0 < h) (S : Orbit11Strip false n k 0 m h) :
    ∃ right j, MassList18Valid n h right j ∧ j+1 = k+0+m ∧
      masslist18P n right j α h = orbit11Point α h (1/2) S.1 ∧
      masslist18C right j α h = orbit11Track k 0 m α h (1/2) := by
  have hn := S.1
  have hk := S.2.1
  rcases S.2.2 with ⟨rfl,_,ht⟩|⟨hm,hl,hu,hc⟩
  · have hk' : 1 < k := by
      have h₁ := (Real.log_pos_iff (by positivity : 0 ≤ (k:ℝ))).mp (hh.trans_eq ht)
      exact_mod_cast h₁
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have he : h = log (1+(j:ℝ)) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_comm (j:ℝ)] using ht
    obtain ⟨hp,hw,_⟩ := masslist18_uniform (n:=n) ha (show 0 < j by omega) he true
    exact ⟨true,j,⟨by omega,by omega,he.le,hh⟩,rfl,
      by simpa only [orbit11Point,if_pos rfl] using hp,
      by simpa only [orbit11Track,if_pos rfl] using hw⟩
  simp only [Orbit11Row,Bool.false_eq_true,if_false] at hc
  rcases hc.1 with rfl|rfl
  · have he : h < log (1+(m:ℝ)) := by simpa only [Nat.cast_one,Nat.cast_zero,add_zero] using hu
    obtain ⟨hp,hw,_⟩ := masslist18_right ha hm hh he S.1
    exact ⟨true,m,⟨hm,by omega,he.le,hh⟩,by omega,hp,hw⟩
  have he : h < log (1+(k:ℝ)) := by
    simpa only [Nat.cast_one,Nat.cast_zero,add_zero,add_comm (k:ℝ) (1:ℝ)] using hu
  obtain ⟨hp,hw,_⟩ := masslist18_left ha hk hl he S.1
  exact ⟨false,k,⟨hk,by omega,he.le,hl⟩,by omega,hp,hw⟩

end Selection
