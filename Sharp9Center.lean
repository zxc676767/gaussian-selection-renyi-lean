import Sharp9Tail
import Sharp9Lower

/-! After the analytic end and centre checks, only a compact
one-variable inequality away from zero remains. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

def Sharp9Center : Prop := ∀ t ∈ Ioo (-2.35:ℝ) (32/15),
  0 ≤ tiltMargin sharp9P (triadOrder-1) sharp9Kappa t

theorem sharp9_center_point (hc : Sharp9Center) (hx : x ∈ Ioo (-32/15:ℝ) (32/15))
    (hy : x < y) :
    sharp9Ratio sharp9Kappa x < sharp9H (nearUniform 3) 0 (triadOrder-1) y := by
  rcases le_or_gt 2.35 y with h|h
  · exact (sharp9_right hx).trans (sharp9_tail h)
  have hk : 0 < sharp9Kappa := by linarith only [sharp9_critical.1]
  have hu : sharp9Kappa < 19/100 := by linarith only [sharp9_cubic_kappa]
  have hw : 0 < 1-sharp9Kappa*(-y)^2/2 := sharp9_weight hk hu
    ⟨by linarith only [h],by linarith only [hx.1,hy]⟩
  have hm := hc (-y) ⟨by linarith only [h],by linarith only [hx.1,hy]⟩
  have hp := nearUniform_law (by decide : 0 < 3)
  unfold sharp9P at hm
  rw [sharp9_formula hp _ _ hw,neg_neg] at hm
  apply (sharp9_ratio_strict hk hu (by linarith only [hx.1]) (by linarith only [h]) hy).trans_le
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hm
    (mul_pos (mul_pos (gaussianJ_pos hp _ _) (gaussianJ_deriv_pos hp _ _)) hw))

theorem sharp9_transfer (hp : Law p)
    (hw : 0 < 1-κ*x^2/2)
    (h : sharp9Ratio κ (-x) < sharp9H (nearUniform 3) 0 β y)
    (he : gaussianM (nearUniform 3) 0 y = gaussianM p v (-(z+x)))
    (hd : deriv (gaussianM p v) (-(z+x)) ≤ deriv (gaussianM (nearUniform 3) 0) y) :
    0 < tiltMargin (fun t => gaussianJ p v (z+t)) β κ x := by
  have hs : sharp9Ratio κ (-x) < sharp9H p v β (-(z+x)) := by
    unfold sharp9H at h ⊢
    rw [he] at h
    exact h.trans_le (sub_le_sub_left (div_le_div_of_nonneg_right hd
      (gaussianM_pos hp _ _).le) _)
  have hJ := gaussianJ_pos hp v (z+x)
  have hD := gaussianJ_deriv_pos hp v (z+x)
  have hpos := mul_pos (sub_pos.mpr hs) (mul_pos (mul_pos hJ hD) hw)
  rw [sharp9_translate hp]
  convert hpos using 1
  unfold sharp9H sharp9Ratio
  rw [nearSecond_eq hp]
  unfold gaussianM nearSecond
  rw [neg_neg,neg_sq,sub_mul (β * _ - _) (κ * (-x) / _),
    mul_left_comm (κ * (-x) / _) (_ * _) _,div_mul_cancel₀ _ hw.ne']
  field_simp
  ring

theorem sharp9_center_rank (hc : Sharp9Center) : RankThree triadOrder := by
  intro n p v i j l hp hn hi hj hl hij hil hjl h2 h1 h3 _
  rcases le_or_gt (16/5) (v i-v l) with hside|hs
  · exact tri8_sides hp hn hi hj hl hij hjl h1 h2 (by linarith only [triad_interval.1]) (Or.inl hside)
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
  have hk : 0 < sharp9Kappa := by linarith only [sharp9_critical.1]
  have hu' : sharp9Kappa < 19/100 := by linarith only [sharp9_cubic_kappa]
  apply sharp9_margin_secant (z := m) (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
    (gaussianJ_twice hp v) (sub_pos.mpr (by linarith only [triad_interval.1] : 1 < triadOrder))
    hk.le (by linarith only [hu']) h2 h1 h3 (by linarith only [hz,h2,hs])
    (by linarith only [hz,h1,hs]) hz
  intro t ht
  obtain ⟨y,hy,he,hd⟩ := sharp9_match hp (by decide : 0 < 3) hn.symm hm hu
    ⟨i,hi,by linarith only [hz,h3,h1]⟩ ⟨l,hl,h3⟩ (-(m+t))
  have hx : -t ∈ Ioo (-32/15:ℝ) (32/15) :=
    ⟨by linarith only [ht.2,hz,h2,hs],by linarith only [ht.1,hz,h1,hs]⟩
  have hw : 0 < 1-sharp9Kappa*t^2/2 := sharp9_weight hk hu'
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  exact sharp9_transfer hp hw (sharp9_center_point hc hx (by linarith only [hy.1])) he hd

theorem sharp9_center_reduced :
    ∃ r ∈ Ioc (0:ℝ) (32/15),
      (∀ t : ℝ, |t| < r → 0 ≤ tiltMargin sharp9P (triadOrder-1) sharp9Kappa t) ∧
      ((∀ t ∈ Ioo (-2.35:ℝ) (32/15), r ≤ |t| →
        0 ≤ tiltMargin sharp9P (triadOrder-1) sharp9Kappa t) → RankThree triadOrder) := by
  obtain ⟨r,hr,hs⟩ := sharp9_critical.2.2
  have hl (t : ℝ) (h : |t| < 2*r/3) : 0 ≤ tiltMargin sharp9P (triadOrder-1) sharp9Kappa t := by
    have hh := abs_lt.mp h
    exact hs.2.2 t ⟨by linarith only [hh.1,hr.1],hh.2⟩
  refine ⟨2*r/3,⟨by linarith only [hr.1],by linarith only [hr.2]⟩,hl,?_⟩
  intro hw
  apply sharp9_center_rank
  intro t ht
  rcases lt_or_ge |t| (2*r/3) with h|h
  · exact hl t h
  exact hw t ht h

theorem sharp9_center_iff (hc : Sharp9Center) (ha : 1 < α) :
    RankThree α ↔ triadOrder ≤ α := by
  refine ⟨sharp9_necessary ha,?_⟩
  intro hα n p v i j l hp hn hi hj hl hij hil hjl h2 h1 h3 hs
  exact scorePower_secant_transfer hp v h1 h2 (by linarith only [triad_interval.1]) hα
    (sharp9_center_rank hc hp hn hi hj hl hij hil hjl h2 h1 h3 hs)

variable {h : ℝ} [NeZero n]

theorem sharp9_center_min_P (ha0 : triadOrder ≤ α) (hc : Sharp9Center)
    (hg : n ≤ 3 ∨ RankGrid) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  tri8_phase_min_P ha0 (RankThree.tri8_box (sharp9_center_rank hc)) hg hh

theorem sharp9_center_max_Q (ha0 : triadOrder ≤ α) (hc : Sharp9Center) (hg : n ≤ 3 ∨ RankGrid)
    (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  tri8_phase_max_Q ha0 (RankThree.tri8_box (sharp9_center_rank hc)) hg hh hu

end Selection


