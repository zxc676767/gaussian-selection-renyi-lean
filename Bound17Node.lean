import Ball12Node
import Bound17Equal
import Bound17Arithmetic
import D17Analytic
import Min12Grid
import Tri8Point

noncomputable section
namespace Selection

set_option maxHeartbeats 2200000 in
theorem bound17_checked {X Y : ℤ} {i j k r s : ℕ} {x y : ℝ}
    (hx : (X:ℝ)/192 = x) (hy : (Y:ℝ)/192 = y)
    (hX : |x| ≤ 9/4) (hY : |y| ≤ 9/2) (hn : x*y*(x+y) ≠ 0)
    {E F G : Ball12} (he : E.Valid (d17g x (x+y))) (hf : F.Valid (d17g (-x) y))
    (hg : G.Valid (d17g (-(x+y)) (-y)))
    (h : bound17Check X Y i j k E F G r s = true) (d : Bool) :
    |10^10*d17Fn d x y-((if d then r else s : ℕ):ℝ)| ≤ 1 := by
  have hp (p q : ℤ) (a b : ℝ) (l : (p:ℝ)/192 = a) (u : (q:ℝ)/192 = b)
      (hd : min12d a b ≤ 16) : (ball12P p q).Valid (tri8Prob a b) := by
    rw [←l,←u] at hd ⊢
    exact ball12_prob ball12_constants hd
  have hz : (↑(X+Y):ℝ)/192 = x+y := by rw [Int.cast_add,add_div,hx,hy]
  have hnx : (↑(-X):ℝ)/192 = -x := by rw [Int.cast_neg,neg_div,hx]
  have hny : (↑(-Y):ℝ)/192 = -y := by rw [Int.cast_neg,neg_div,hy]
  have hnz : (↑(-(X+Y)):ℝ)/192 = -(x+y) := by rw [Int.cast_neg,neg_div,hz]
  have hd := min12_node_radius hX hY
  have ha := hp _ _ _ _ hx hz (by unfold min12d; linarith only [hd])
  have hb := hp _ _ _ _ hnx hy (by unfold min12d; linarith only [hd])
  have hc := hp _ _ _ _ hnz hny (by unfold min12d; linarith only [hd])
  have ax := ball12_x X
  have ay := ball12_x Y
  rw [hx] at ax
  rw [hy] at ay
  simp only [bound17Check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hu,hv⟩,hw'⟩,ht⟩,hs⟩ := h
  have au := bound17_power ha (ball12_positive _ _) hu d
  have av := bound17_power hb (ball12_positive _ _) hv d
  have aw := bound17_power hc (ball12_positive _ _) hw' d
  obtain ⟨h1,h2,h3⟩ := d17_profile x y
  unfold d17Fn d17Test d16Kernel
  dsimp only
  rw [h1,h2,h3]
  apply bound17_test (d := d) ax ay ha hb hc he hf hg au av aw
  · exact bound17_equal _ _ _ _ hn (ball12_positive _ _) (ball12_positive _ _) (ball12_positive _ _)
  · cases d
    · exact hs
    · exact ht

end Selection
