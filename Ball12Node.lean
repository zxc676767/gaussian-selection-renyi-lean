import Ball12Constants
import Ball12Identity
import Min12Grid
import Tri8Point

noncomputable section
namespace Selection

theorem ball12_positive (x y : ℝ) : 0 < tri8Prob x y :=
  (tri8_mass_eval x y) ▸ tri8_mass_pos x y

set_option maxHeartbeats 1200000 in
theorem ball12_checked {X Y : ℤ} {i j k r s : ℕ} {x y : ℝ}
    (hx : (X:ℝ)/192 = x) (hy : (Y:ℝ)/192 = y)
    (hX : |x| ≤ 9/4) (hY : |y| ≤ 9/2) (hn : x*y*(x+y) ≠ 0)
    (h : ball12Check X Y i j k r s = true) (d : Bool) :
    |10^16*hess12Test x y (ball12T d)-((if d then r else s : ℕ):ℝ)| ≤ 1 := by
  have hp (p q : ℤ) (a b : ℝ) (l : (p:ℝ)/192 = a) (u : (q:ℝ)/192 = b)
      (hd : min12d a b ≤ 16) : (ball12P p q).Valid (tri8Prob a b) := by
    rw [←l,←u] at hd ⊢
    exact ball12_prob ball12_constants hd
  have hw (p q : ℤ) (a b : ℝ) (l : (p:ℝ)/192 = a) (u : (q:ℝ)/192 = b)
      (hd : min12d a b ≤ 16) : (ball12Edge p q).Valid (tri8Weight a b) := by
    rw [←l,←u] at hd ⊢
    exact ball12_edge ball12_constants hd
  have hz : (↑(X+Y):ℝ)/192 = x+y := by rw [Int.cast_add,add_div,hx,hy]
  have hnx : (↑(-X):ℝ)/192 = -x := by rw [Int.cast_neg,neg_div,hx]
  have hny : (↑(-Y):ℝ)/192 = -y := by rw [Int.cast_neg,neg_div,hy]
  have hnz : (↑(-(X+Y)):ℝ)/192 = -(x+y) := by rw [Int.cast_neg,neg_div,hz]
  have hd := min12_node_radius hX hY
  have ha := hp _ _ _ _ hx hz (by unfold min12d; linarith only [hd])
  have hb := hp _ _ _ _ hnx hy (by unfold min12d; linarith only [hd])
  have hc := hp _ _ _ _ hnz hny (by unfold min12d; linarith only [hd])
  have he := hw _ _ _ _ hz hx (by unfold min12d; linarith only [hd])
  have hf := hw _ _ _ _ hx hz (by unfold min12d; linarith only [hd])
  have hg := hw _ _ _ _ hny hnz (by unfold min12d; linarith only [hd])
  have ax := ball12_x X
  have ay := ball12_x Y
  rw [hx] at ax
  rw [hy] at ay
  simp only [ball12Check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hu,hv⟩,hw'⟩,ht⟩,hs⟩ := h
  have au := ball12_power ha (ball12_positive _ _) hu d
  have av := ball12_power hb (ball12_positive _ _) hv d
  have aw := ball12_power hc (ball12_positive _ _) hw' d
  apply ball12_test (d := d) ax ay ha hb hc he hf hg au av aw
  · exact ball12_equal _ _ _ _ hn (ball12_positive _ _) (ball12_positive _ _) (ball12_positive _ _)
  · cases d
    · exact hs
    · exact ht

end Selection
