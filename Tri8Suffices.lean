import Tri8Box
import Tri8Arms

/-! Sufficiency of the explicit bounded tests, including both
one-dimensional edges and every finite ambient dimension. -/
noncomputable section
open Real SharpGap Set
namespace Selection
variable {α : ℝ}

theorem Tri8Box.secant (h : Tri8Box α) (ha : 1.23 ≤ α) {n : ℕ} {p v : Fin n → ℝ}
    {i j k : Fin n} (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v j ≤ v i) (h2 : v k ≤ v j) (h3 : v k < v i) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  by_cases ht : 16/5 ≤ v i-v k ∨ 2.8 ≤ v i-v j ∨ 2.91 ≤ v j-v k
  · exact tri8_sides hp hn hi hj hk hij hjk h1 h2 (by linarith only [ha]) ht
  push_neg at ht
  rcases le_or_gt (2*(v i-v k)) (α-triadOrder) with hcut|hcut
  · exact tri8_inner hp hn hi hj hk hij hjk h1 h2 h3 hcut
  rcases h1.eq_or_lt with htop|htop
  · have he : 0 < v j-v k := sub_pos.mpr (h3.trans_eq htop.symm)
    exact (tri8_top_equiv hp hn hi hj hk hij hik hjk htop.symm rfl he α).mpr
      (h.2.1 _ he ht.2.2 (by linarith only [hcut,htop]))
  have hd := sub_pos.mpr htop
  rcases h2.eq_or_lt with hbot|hbot
  · exact (tri8_bottom_equiv hp hn hi hj hk hij hik hjk rfl hbot.symm hd α).mpr
      (h.2.2 _ hd ht.2.1 (by linarith only [hcut,hbot]))
  have he := sub_pos.mpr hbot
  exact (tri8_body_equiv hn hi hj hk hij hik hjk rfl rfl hd he α).mpr
    (h.1 _ _ hd he ht.2.1 ht.2.2 (by linarith only [ht.1]) (by linarith only [hcut]))

theorem tri8_box_iff (ha : 1.23 ≤ α) : RankThree α ↔ Tri8Box α := by
  refine ⟨RankThree.tri8_box,?_⟩
  intro h n p v i j k hp hn hi hj hk hij hik hjk h2 h1 h3 _
  exact h.secant ha hp hn hi hj hk hij hik hjk h1 h2 h3

theorem tri8_rank_exact (h : Tri8Box triadOrder) : RankThree triadOrder :=
  (tri8_box_iff (by linarith only [triad_interval.1] : 1.23 ≤ triadOrder)).mpr h

end Selection
