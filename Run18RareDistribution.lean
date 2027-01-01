import Run18RareErase

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} [NeZero n] {i : Fin n} {r : Fin n → Fin n}

theorem Rare18Erase.cdf (s : Rare18Erase i r) (a : Fin n → ℝ) (t : ℝ) :
    (gaussianSpace n {x | mix18Top r a x < t}).toReal ≤
      ∏ j ∈ Finset.univ.erase i, gaussianPhi (t + -a j) := by
  have hs : {x | mix18Top r a x < t} ⊆
      ⋂ j ∈ Finset.univ.erase i, (fun x : Fin n → ℝ => x j) ⁻¹' Iio (t-a j) := by
    intro x hx
    apply mem_iInter₂.mpr
    intro j hj
    have hl := le_topValue (fun k => x (r k)+a (r k)) j
    have hh : x (r j)+a (r j) < t := hl.trans_lt hx
    rw [s.fix j (Finset.mem_erase.mp hj).1] at hh
    exact (lt_sub_iff_add_lt.mpr hh)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hs)).trans_eq ?_
  rw [canonical_rectangle n (Finset.univ.erase i) (fun j => Iio (t-a j)),ENNReal.toReal_prod]
  simp [gaussianPhi,sub_eq_add_neg]

theorem Rare18Erase.loss (s : Rare18Erase i r) (hn : 1 < n) (a : Fin n → ℝ) (v : ℝ) :
    v+value18A i a - mix18Mean r a ≤ 1/((↑(n-1 : ℕ) : ℝ)*gaussianOmega v) := by
  let z := v+value18A i a
  have h := mix18_top_int r a
  have hm : (↑(n-1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu := value18_deficit h
    (mul_pos (Nat.cast_pos.mpr (show 0 < n-1 by omega)) (gaussianOmega_pos v)) z
  have he : z-mix18Mean r a = ∫ x, z-mix18Top r a x ∂gaussianSpace n := by
    rw [integral_sub (integrable_const z) h]
    simp [mix18Mean]
  refine he.trans_le ((integral_mono ((integrable_const z).sub h)
    ((integrable_const z).sub h).pos_part (fun _ => le_max_left _ _)).trans (hu ?_))
  intro u _
  refine (s.cdf a _).trans ((value18_product _ _ v _).trans_eq ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  unfold z value18A
  congr 1
  rw [show ∀ t : ℝ, v+t-u-v = t-u by intro t;ring,
    mul_sub (↑(n-1 : ℕ) : ℝ),mul_div_cancel₀ _ hm]
  ring

end Selection
