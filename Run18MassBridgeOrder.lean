import Fill15Final

/-! Relabeling a decreasing vector cannot change its sorted representative. Count threshold exceedances at a putative discrepancy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j : ℕ} {p q : Fin n → ℝ} {right : Bool}

theorem massbridge18_le (hp : Antitone p) (hq : Antitone q)
    (σ : Equiv.Perm (Fin n)) (he : p = q ∘ σ) (i : Fin n) : p i ≤ q i := by
  by_contra! hlt
  let test (x : ℝ) : ℕ := if p i ≤ x then 1 else 0
  have heq : (∑ j, test (p j)) = ∑ j, test (q j) := by
    exact (Finset.sum_congr rfl (fun j _ => congrArg test (congrFun he j))).trans
      (Equiv.sum_comp σ (fun j => test (q j)))
  have hlt' : (∑ j, test (q j)) < ∑ j, test (p j) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · rcases le_total j i with hj|hj
      · simp only [test,if_pos (hp hj)]
        split <;> omega
      simp only [test,if_neg (show ¬p i ≤ q j from fun h => hlt.not_le (h.trans (hq hj)))]
      exact Nat.zero_le _
    simp [test,hlt]
  exact hlt'.ne heq.symm

theorem massbridge18_equal (hp : Antitone p) (hq : Antitone q)
    (σ : Equiv.Perm (Fin n)) (he : p = q ∘ σ) : p = q := by
  have he' : q = p ∘ σ.symm := by ext i; simp [he]
  exact funext fun i => le_antisymm (massbridge18_le hp hq σ he i)
    (massbridge18_le hq hp σ.symm he' i)

theorem massbridge18_order (ha : 1 < α) (S : Orbit11Strip false n k 0 m h) :
    Antitone (orbit11Point α h (1/2) S.1) := by
  rcases S.2.2 with ⟨hm,_,he⟩|⟨hm,lo,hi,_⟩
  · rw [orbit11Point,if_pos hm]
    have hn := S.1
    obtain ⟨ht,_⟩ := (orbit11_uniform_iff (p:=orbit11Uniform n k) ha S.2.1).mpr
      ⟨by omega,he,rfl⟩
    exact ht.2.2.2
  have H : Orbit11Shape k 0 m (1/2) := ⟨S.2.1,hm,by norm_num,by norm_num⟩
  obtain ⟨hz,hy,hx⟩ := H.ordered (H.scale ha lo hi).1
  rw [orbit11Point,if_neg hm.ne',orbit11_direct_eq H ha lo hi]
  exact Orbit11Block.canon_antitone S.1 hz.le hy.le hx.le

end Selection
