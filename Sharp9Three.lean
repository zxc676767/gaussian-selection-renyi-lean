import Sharp9Match
import Sharp9Criterion
import Tri8Orbit

/-! The full critical three-label problem follows from a single
weak differential inequality for the equal-price kernel. The small
radius form also covers the two double-root edges. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

theorem sharp9_small {i j l : Fin n} {r : ℝ} (hc : Sharp9Test κ (α-1) r)
    (hr : r ≤ 16/5) (hα : 1 < α) (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hl : 0 < p l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h1 : v j ≤ v i) (h2 : v l ≤ v j) (h3 : v l < v i)
    (hs : v i-v l ≤ r) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v l) := by
  let m := (v i+v j+v l)/3
  have hz : v i+v j+v l = 3*m := by unfold m; ring
  have hm : (∑ u ∈ positiveSupport p, v u) = ((3:ℕ):ℝ)*m := by
    rw [tri8_support hn hi hj hl hij hil hjl]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hij,hil,hjl,
      or_self,not_false_eq_true,Finset.sum_singleton]
    push_cast
    linarith only [hz]
  have hu (u) (hu : 0 < p u) : v u ≤ v i :=
    (tri8_range hn hi hj hl hij hjl h1 h2 h3 u hu).2
  apply sharp9_margin_secant (z := m) (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
    (gaussianJ_twice hp v) (sub_pos.mpr hα) hc.1.le (by linarith only [hc.2.1]) h2 h1 h3
    (by linarith only [hz,hs,hr,h1,h2]) (by linarith only [hz,hs,hr,h1,h2]) hz
  intro t h
  obtain ⟨y,hy,he,hd⟩ := sharp9_match hp (by decide : 0 < 3) hn.symm hm hu
    ⟨i,hi,by linarith only [hz,h3,h1]⟩ ⟨l,hl,h3⟩ (-(m+t))
  exact sharp9_lift hp hc hr
    ⟨by linarith only [h.2,hz,h2,hs],by linarith only [hy.1]⟩
    (by linarith only [hy.2,h.1,hs]) he hd

theorem sharp9_three (ha : 1.23 ≤ α) (hc : Sharp9Test κ (α-1) (16/5)) :
    RankThree α := by
  intro n p v i j k hp hn hi hj hk hij hik hjk h2 h1 h3 _
  rcases le_total (v i-v k) (16/5) with hs|hs
  · exact sharp9_small hc le_rfl (by linarith only [ha]) hp hn hi hj hk hij hik hjk h1 h2 h3 hs
  exact tri8_sides hp hn hi hj hk hij hjk h1 h2 (by linarith only [ha]) (Or.inl hs)

theorem sharp9_box (hc : Sharp9Test κ (triadOrder-1) (16/5)) : Tri8Box triadOrder := by
  have ha : 1.23 ≤ triadOrder := by linarith only [triad_interval.1]
  exact (tri8_box_iff ha).mp (sharp9_three ha hc)

variable {h : ℝ} [NeZero n]

theorem sharp9_min_P (ha0 : triadOrder ≤ α) (hc : Sharp9Test κ (triadOrder-1) (16/5))
    (hg : n ≤ 3 ∨ RankGrid) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  tri8_phase_min_P ha0 (sharp9_box hc) hg hh

theorem sharp9_max_Q (ha0 : triadOrder ≤ α) (hc : Sharp9Test κ (triadOrder-1) (16/5)) (hg : n ≤ 3 ∨ RankGrid)
    (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  tri8_phase_max_Q ha0 (sharp9_box hc) hg hh hu

end Selection


