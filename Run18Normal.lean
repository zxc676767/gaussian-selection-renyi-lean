import Run18Total
import Upper17Stable

/-! Recover the winning root from a maximizing ray. The angle is
normalized to one half on binary rows. -/
noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} [NeZero n] {a h u d : ℝ}

def run18Normalize (l : ℕ) (u : ℝ) := if l = 0 then 1/2 else u

theorem run18_normal (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (B : Orbit11Block n k l m) (H : Orbit11Shape k l m u) (hd : 0 < d)
    (hp : Orbit11Opt true a h (B.ray u d)) :
    run18Normalize l u ∈ run18Roots n k l m a h ∧
    B.ray u d = run18Ray a h B (run18Normalize l u) := by
  obtain ⟨_,hs,_⟩ := max_solution ha hh.1 hh.2 hp.1 hp.2.1 hp.2.2
  obtain ⟨hz,hy,hx⟩ := H.ordered hd
  have L := B.levels H.left H.right hz hy hx
  obtain ⟨R,hr⟩ := L.priced ha hs
  have he : L.block = B := by
    obtain ⟨e,f,g⟩ := run18_class B H.left H.right hz hy hx
    exact run18_blocks_ext e.symm f.symm g.symm
  rw [he] at hr
  have hu : run18Normalize l u = orbit11Fraction l a (orbit11A k l m u d)
      (orbit11B k l m u d) (orbit11C k l m u d) := by
    by_cases hl : l = 0
    · exact (if_pos hl).trans (R.pair hl).symm
    exact (if_neg hl).trans ((B.ray_inj H R.shape hd hr).2 (Nat.pos_of_ne_zero hl))
  rw [hu]
  have hw := (run18_ray_data ha B R).2.2
  change B.ray u d = run18Ray a h B _ at hr
  rw [← hr] at hw
  exact ⟨⟨R,hw.symm.trans ((orbit11_max_test ha hp.1 hp.2.1).mp hp.2.2)⟩,hr⟩

theorem run18_point (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (H : k+l+(n-(k+l)) ≤ n)
    (hu : u ∈ Ioo (0:ℝ) 1)
    (he : orbit11Track k l (n-(k+l)) a h u = fill15Upper n a h) :
    run18Normalize l u ∈ run18Roots n k l (n-(k+l)) a h ∧
      orbit11Point a h u H = orbit11Law a h (run18Normalize l u) H := by
  have ho : Orbit11Opt true a h (orbit11Point a h u H) :=
    (fill15_upper ha hh).mpr ⟨k,l,hr,H,_,hu,he,Equiv.refl _,rfl⟩
  obtain ⟨T,lo,hi⟩ := upper17_shape hh hr hu
  rw [orbit11Point,if_neg T.right.ne',orbit11_direct_eq T ha lo hi] at ho ⊢
  exact run18_normal ha hh (Orbit11Block.canon H) T (T.scale ha lo hi).1 ho

end Selection

