import FisherKernel

/-! The curvature bound for an arbitrary product, including repeated
offsets. The upper endpoint condition on the offset is unnecessary. -/
noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ}

theorem gaussianM_fisher (hp : Law p) (hn : 2 ≤ (positiveSupport p).card)
    {x : ℝ} {i : Fin n} (hi : 0 < p i) (hx : v i ≤ x) :
    0 < deriv (gaussianM p v) (-x) ∧
      deriv (gaussianM p v) (-x) < 1 - 1 / ((positiveSupport p).card : ℝ) := by
  let N : ℝ := (positiveSupport p).card
  have hN : 2 ≤ N := by unfold N; exact_mod_cast hn
  have h : 0 < N := by linarith
  have ha : 0 < 1/N := by positivity
  have hb : 1/N ≤ 1/2 := (div_le_div_iff₀ h (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  have he : 1/N*N = 1 := div_mul_cancel₀ _ h.ne'
  obtain ⟨A,hA,hc⟩ := fisher_compensation hp hi hx ha hb he (gaussianM p v (-x))
  exact ⟨gaussianM_deriv_pos hp v _,fisher_conclude hp v x (1-1/N) A hA hc⟩

def hullJ (v : Fin n → ℝ) (x : ℝ) :=
  ∫ z : ℝ, (∏ i, gaussianPhi (z-v i)) * gaussianOmega (z-x)

/-- Lemma 197. For all arguments at or above any one offset, the negative
derivative of the logarithmic score lies strictly between 0 and 1-1/n. -/
theorem lemma197 (hn : 2 ≤ n) (v : Fin n → ℝ) (x : ℝ) (hx : ∃ i, v i ≤ x) :
    0 < -deriv (fun u => deriv (hullJ v) u / hullJ v u) x ∧
    -deriv (fun u => deriv (hullJ v) u / hullJ v u) x < 1-1/(n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let q : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hq : ∀ i, 0 < q i := fun _ => by unfold q; positivity
  have hl : Law q := by
    refine ⟨fun i => (hq i).le,?_⟩
    simp only [q, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hs : positiveSupport q = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (hq i))
  have hc : (positiveSupport q).card = n := by simp [hs]
  have he : hullJ v = gaussianJ q v := by
    funext u
    simp only [hullJ,gaussianJ,gaussianK,hs]
  have hf : (fun u => deriv (hullJ v) u / hullJ v u) = fun u => gaussianM q v (-u) := by
    funext u
    simp only [he,gaussianM,neg_neg]
  obtain ⟨i,hi⟩ := hx
  have hb := gaussianM_fisher hl (show 2 ≤ (positiveSupport q).card by rw [hc]; exact hn) (hq i) hi
  rw [hc] at hb
  have hd := (((gaussianM_smooth hl v).1 _).hasDerivAt).comp x (hasDerivAt_id' x).neg
  simp only [Function.comp_def,mul_neg,mul_one] at hd
  rw [hf,hd.deriv,neg_neg]
  exact hb

end Selection
