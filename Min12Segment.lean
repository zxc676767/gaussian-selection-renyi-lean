import Min12Function

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {f g l : ℝ → ℝ} {t s : ℝ}

theorem min12_segment_pos (hl : ConcaveOn ℝ univ l)
    (h₀ : 0 < l (1/14)) (h₁ : 0 < l (1/4)) (hs : s ∈ Ioo (1/14:ℝ) (1/4)) :
    0 < l s := by
  have ha : 0 < (1/4-s)*(28/5) := mul_pos (sub_pos.mpr hs.2) (by norm_num)
  have hb : 0 < (s-1/14)*(28/5) := mul_pos (sub_pos.mpr hs.1) (by norm_num)
  have hh := hl.2 (mem_univ (1/14:ℝ)) (mem_univ (1/4:ℝ)) ha.le hb.le (by ring)
  simp only [smul_eq_mul,show (1/4-s)*(28/5)*(1/14)+(s-1/14)*(28/5)*(1/4) = s by ring] at hh
  exact (add_pos (mul_pos ha h₀) (mul_pos hb h₁)).trans_le hh

theorem min12_segment_neg
    (hf : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (hg : ∀ s, 0 < s → ∃ v, HasDerivAt g v s ∧ l s ≤ v)
    (hl : ConcaveOn ℝ univ l)
    (hf₀ : f (1/14) < 0) (hf₁ : f (1/4) < 0)
    (hl₀ : 0 < l (1/14)) (hl₁ : 0 < l (1/4))
    (ht : t ∈ Icc (1/14:ℝ) (1/4)) :
    f t < 0 := by
  rcases ht.1.eq_or_lt with h|h
  · rwa [←h]
  rcases ht.2.eq_or_lt with h'|h'
  · rwa [h']
  have hb : (0:ℝ) < 1/14 := by norm_num
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope f g h
    (fun s hs => (hf s (hb.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hf s (hb.trans hs.1))
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f g h'
    (fun s hs => (hf s ((hb.trans h).trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hf s ((hb.trans h).trans hs.1))
  have hg' (s : ℝ) (hs : u ≤ s) : HasDerivAt g (deriv g s) s ∧ l s ≤ deriv g s := by
    obtain ⟨z,hz,hz'⟩ := hg s ((hb.trans hu.1).trans_le hs)
    rw [hz.deriv]
    exact ⟨hz,hz'⟩
  have huv := hu.2.trans hv.1
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope g (deriv g) huv
    (fun s hs => (hg' s hs.1).1.continuousAt.continuousWithinAt)
    (fun s hs => (hg' s hs.1.le).1)
  have hgpos := (min12_segment_pos hl hl₀ hl₁
    ⟨hu.1.trans hw.1,hw.2.trans hv.2⟩).trans_le (hg' w hw.1.le).2
  rw [hw',lt_div_iff₀ (sub_pos.mpr huv),zero_mul,sub_pos] at hgpos
  by_contra! hcontra
  rw [hu',hv'] at hgpos
  exact hgpos.not_le ((div_neg_of_neg_of_pos (sub_neg.mpr (hf₁.trans_le hcontra))
    (sub_pos.mpr h')).le.trans (div_pos (sub_pos.mpr (hf₀.trans_le hcontra))
    (sub_pos.mpr h)).le)

def Min12Ends (A B C U V p q : ℝ) :=
  min12F A B C U V p q (1/14) < 0 ∧ min12F A B C U V p q (1/4) < 0 ∧
    0 < min12L A B U V p q (1/14) ∧ 0 < min12L A B U V p q (1/4)

theorem min12_ends_neg {A B C U V p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 < p) (hq : 0 < q) (hh : Min12Ends A B C U V p q)
    (ht : t ∈ Icc (1/14:ℝ) (1/4)) : min12F A B C U V p q t < 0 := by
  obtain ⟨hf₀,hf₁,hl₀,hl₁⟩ := hh
  let g := fun s => min12PieceD A (U*p) p s + min12PieceD B (V*q) (-q) s
  refine min12_segment_neg (g := g) ?_ ?_ ?_ hf₀ hf₁ hl₀ hl₁ ht
  · intro s hs
    exact ((min12_piece_deriv hp.ne' hs A (U*p)).add
      (min12_piece_deriv (neg_ne_zero.mpr hq.ne') hs B (V*q))).add_const C
  · intro s hs
    exact ⟨_,(min12_piece_second hp.ne' hs A (U*p)).add
      (min12_piece_second (neg_ne_zero.mpr hq.ne') hs B (V*q)),
      add_le_add (min12_piece_lower hA (U*p) hp.ne' hs)
        (min12_piece_lower hB (V*q) (neg_ne_zero.mpr hq.ne') hs)⟩
  exact (min12_under_concave A (U*p) p).add (min12_under_concave B (V*q) (-q))

end Selection
