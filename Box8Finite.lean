import Box8Support
import Box8Curve

/-! All dimensions can be reduced to full-support problems with
an absolute upper bound on dimension, independent of the order. -/
noncomputable section
open Real Set Finset
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

def Box8Case (α h : ℝ) (q v : Fin n → ℝ) : Prop :=
  1/10^9 < α-1 ∧ α < 24/17 ∧
  3 ≤ n ∧ n ≤ 1 + rankN (rankR (α-1)) ∧ n ≤ 1 + rankN 95000 ∧
  (∀ i, 0 < q i) ∧ PriceSolution α h q v ∧ RankBox q v (α-1) ∧
  gaussianM q v 0 < 130 ∧
  (α-1 ≤ 1/100 → NearMinimumShape q ∧ Box8Interior q v α) ∧
  IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} q

theorem box8_case (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p)
    (hf : ∀ j, 0 < p j) (hu : 2 < (positiveMasses p).card) :
    ∃ v, Box8Case α h p v := by
  have hh : α < 24/17 := lt_of_not_ge fun h =>
    not_lt_of_ge (gaussian_strong_min_two h hp he hm) hu
  obtain ⟨hc,v,hs,hb⟩ := rank_min_law ha hp he hm (box8_exception hu)
  have hloc : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  obtain ⟨hl,h0,hi⟩ := hs.box8_interior ha hloc hu
  have ht : positiveSupport p = Finset.univ := by
    ext i
    simp [mem_positiveSupport,hf i]
  have hcard : (positiveSupport p).card = n := by simp [ht]
  rw [hcard] at hc
  have h3 : 3 ≤ n := (hu.trans_le
    (show (positiveMasses p).card ≤ n from card_image_le.trans hcard.le))
  exact ⟨v,hl,hh,h3,hc,hc.trans (Nat.add_le_add_left (box8_ranks hl) _),hf,hs,hb,h0,hi,hm⟩

theorem gaussian_box8_finite (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {x | Law x ∧ entropy α x = h} p) :
    (positiveMasses p).card ≤ 2 ∨
      ∃ (m : ℕ) (hm : NeZero m) (q v : Fin m → ℝ), SameMasses p q ∧
        @Box8Case m hm α h q v ∧ 2 < (positiveMasses q).card := by
  rcases le_or_gt (positiveMasses p).card 2 with hu|hu
  · exact Or.inl hu
  haveI hr : NeZero (positiveSupport p).card := ⟨(support_pos hp).ne'⟩
  obtain ⟨q,hq,hqe,hf,hqm,h3,hs⟩ := box8_down ha hp he hm hu
  obtain ⟨v,hv⟩ := box8_case ha hq hqe hqm hf h3
  exact Or.inr ⟨_,hr,q,v,hs,hv,h3⟩

end Selection
