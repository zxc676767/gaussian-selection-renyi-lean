import Orbit11Recover

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m r s t : ℕ} {α h x y z a b c u : ℝ} {p : Fin n → ℝ}

namespace Orbit11Levels
variable (L : Orbit11Levels p k l m x y z)
include L

theorem perm (σ : Equiv.Perm (Fin n)) : Orbit11Levels (p ∘ σ) k l m x y z :=
  ⟨L.pos,L.low,L.top,L.left,L.right,(massClass_perm p x σ).trans L.cardA,
    (massClass_perm p y σ).trans L.cardB,(massClass_perm p z σ).trans L.cardC,
    fun i => L.cover (σ i)⟩

theorem identify (M : Orbit11Levels p r s t a b c) (α : ℝ) :
    k = r ∧ l = s ∧ m = t ∧ orbit11Fraction l α x y z = orbit11Fraction s α a b c := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := M.exists_a
  have hxa := le_antisymm (hi.symm.trans_le (M.upper i)) (hj.symm.trans_le (L.upper j))
  obtain ⟨v,hv⟩ := L.exists_c
  obtain ⟨w,hw⟩ := M.exists_c
  have hzc := le_antisymm ((L.lower w (M.pos.trans_eq hw.symm)).trans_eq hw)
    ((M.lower v (L.pos.trans_eq hv.symm)).trans_eq hv)
  rw [← hxa,← hzc] at M ⊢
  have hkr := L.cardA.symm.trans M.cardA
  have hmt := L.cardC.symm.trans M.cardC
  have he := L.size.symm.trans M.size
  have hls : l = s := by omega
  refine ⟨hkr,hls,hmt,?_⟩
  subst s
  by_cases hl : l = 0
  · simp [orbit11Fraction,hl]
  obtain ⟨j,hj⟩ := L.exists_b (Nat.pos_of_ne_zero hl)
  have hyb : y = b := by
    rcases M.cover j with e|e|e|e
    · exact (L.top.ne (hj.symm.trans e)).elim
    · exact hj.symm.trans e
    · exact (L.low.ne' (hj.symm.trans e)).elim
    exact ((L.pos.trans L.low).ne' (hj.symm.trans e)).elim
  rw [hyb]

end Orbit11Levels

theorem Orbit11Block.levels (B : Orbit11Block n k l m)
    (hk : 0 < k) (hm : 0 < m) (hz : 0 < z) (hy : z < y) (hx : y < x) :
    Orbit11Levels (B.vector x y z) k l m x y z := by
  refine ⟨hz,hy,hx,hk,hm,?_,?_,?_,?_⟩
  · simp [B.class_count hz hy hx]
  · simp [B.class_count hz hy hx,hx.ne]
  · simp [B.class_count hz hy hx,hy.ne,(hy.trans hx).ne]
  intro i
  unfold vector
  split_ifs <;> simp

theorem Orbit11Root.identify (R : Orbit11Root k l m α h u) (ha : 1 < α)
    (hn : k+l+m ≤ n) :
    ∃ x y z, Orbit11Levels (orbit11Law α h u hn) k l m x y z ∧
      u = orbit11Fraction l α x y z := by
  obtain ⟨hz,hy,hx⟩ := R.shape.ordered (R.scale ha).1
  refine ⟨_,_,_,(Orbit11Block.canon hn).levels R.shape.left R.shape.right hz hy hx,?_⟩
  by_cases hl : l = 0
  · rw [orbit11Fraction,if_pos hl]
    exact R.pair hl
  rw [orbit11Fraction,if_neg hl]
  have ht := sub_pos.mpr (Real.rpow_lt_rpow hz.le (hy.trans hx) (sub_pos.mpr ha))
  exact (eq_div_iff ht.ne').mpr (sub_eq_zero.mp (R.triple (Nat.pos_of_ne_zero hl))).symm

end Selection
