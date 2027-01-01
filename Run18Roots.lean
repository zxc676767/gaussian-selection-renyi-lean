import Run18Labels
import Upper17Finite

/-! A winning root together with an ordered assignment of labels
determines the corresponding maximizing law. -/
noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} {p : Fin n → ℝ} {a h u v : ℝ}

def run18Roots (n k l m : ℕ) (a h : ℝ) : Set ℝ :=
  {u | Orbit11Root k l m a h u ∧ orbit11Width k l m a h u = orbit11Answer true n a h}

def run18Ray (a h : ℝ) (B : Orbit11Block n k l m) (u : ℝ) : Fin n → ℝ :=
  B.ray u (orbit11Radius k l m a h u)

theorem run18_identify (ha : 1 < a) (B : Orbit11Block n k l m)
    (R : Orbit11Root k l m a h u) :
    ∃ x y z, Orbit11Levels (run18Ray a h B u) k l m x y z ∧
      u = orbit11Fraction l a x y z := by
  obtain ⟨σ,hσ⟩ := B.ray_orbit R.shape (R.scale ha).1
  obtain ⟨x,y,z,L,hu⟩ := R.identify ha B.bound
  exact ⟨x,y,z,by rw [run18Ray,hσ]; exact L.perm σ,hu⟩

theorem run18_class {x y z : ℝ} (B : Orbit11Block n k l m)
    (hk : 0 < k) (hm : 0 < m) (hz : 0 < z) (hy : z < y) (hx : y < x) :
    B.first = massClass (B.vector x y z) x ∧ B.second = massClass (B.vector x y z) y ∧
    B.third = massClass (B.vector x y z) z := by
  have L := B.levels hk hm hz hy hx
  exact ⟨Finset.eq_of_subset_of_card_le (fun _ hi => mem_massClass.mpr (B.vecA hi))
      (L.cardA.trans B.cardA.symm).le,
    Finset.eq_of_subset_of_card_le (fun _ hi => mem_massClass.mpr (B.vecB hi))
      (L.cardB.trans B.cardB.symm).le,
    Finset.eq_of_subset_of_card_le (fun _ hi => mem_massClass.mpr (B.vecC hi))
      (L.cardC.trans B.cardC.symm).le⟩

theorem run18_inj (ha : 1 < a) {B C : Orbit11Block n k l m}
    (R : Orbit11Root k l m a h u) (S : Orbit11Root k l m a h v)
    (he : run18Ray a h B u = run18Ray a h C v) : B = C ∧ u = v := by
  have huv : u = v := by
    obtain ⟨x,y,z,L,hu⟩ := run18_identify ha B R
    obtain ⟨x',y',z',M,hv⟩ := run18_identify ha C S
    rw [he] at L
    exact hu.trans (((L.identify M a).2.2.2).trans hv.symm)
  subst v
  obtain ⟨hz,hy,hx⟩ := R.shape.ordered (R.scale ha).1
  have hb := run18_class B R.shape.left R.shape.right hz hy hx
  have hc := run18_class C R.shape.left R.shape.right hz hy hx
  unfold run18Ray Orbit11Block.ray at he
  rw [he] at hb
  exact ⟨run18_blocks_ext (hb.1.trans hc.1.symm) (hb.2.1.trans hc.2.1.symm)
    (hb.2.2.trans hc.2.2.symm),rfl⟩

end Selection

