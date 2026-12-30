import Tri8Compare
import Tri8Diagonal
import StrongShortScale
import ThresholdReduction

/-! On the open supercritical side we have an effective strip at
the diagonal, not merely an existence neighbourhood. -/
noncomputable section
open Real SharpGap Set
namespace Selection

theorem tri8_divided_strict {a b c : ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hab : b ≤ a) (hbc : c ≤ b) (hac : c < a)
    (hg : StrictMonoOn (deriv f) (Icc c a)) :
    0 < divided f a b - divided f b c := by
  have hm (x y : ℝ) (h : x < y) : ∃ z ∈ Ioo x y, deriv f z = divided f y x := by
    rw [divided,if_neg h.ne]
    exact exists_hasDerivAt_eq_slope f (deriv f) h
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivAt)
  rw [sub_pos]
  rcases hab.eq_or_lt with e|e
  · subst b
    obtain ⟨t,ht,he⟩ := hm c a hac
    rw [← he,divided,if_pos rfl]
    exact hg (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hac.le) ht.2
  obtain ⟨t,ht,he⟩ := hm b a e
  have ht' : t ∈ Icc c a := ⟨hbc.trans ht.1.le,ht.2.le⟩
  rw [← he]
  rcases hbc.eq_or_lt with h|h
  · subst c
    rw [divided,if_pos rfl]
    exact hg (left_mem_Icc.mpr e.le) ht' ht.1
  obtain ⟨z,hz,hz'⟩ := hm c b h
  rw [← hz']
  exact hg ⟨hz.1.le,hz.2.le.trans hab⟩ ht' (hz.2.trans ht.1)

variable {n : ℕ} {p v : Fin n → ℝ} {α a b c : ℝ} {i j k : Fin n}

theorem tri8_curvature_test (hp : Law p) (ha : 1 < α)
    (hab : b ≤ a) (hbc : c ≤ b) (hac : c < a)
    (h : ∀ t ∈ Icc c a, 0 < (α-1-1)*(deriv (gaussianJ p v) t)^2 +
      gaussianJ p v t * deriv (deriv (gaussianJ p v)) t) :
    0 < divided (scorePower p v α) a b - divided (scorePower p v α) b c := by
  have hp' := gaussianJ_pos hp v
  have hd := gaussianJ_differentiable hp v
  have h2 (t : ℝ) := short_power_second hp' hd ((gaussianJ_twice hp v) t).hasDerivAt (α-1)
  unfold scorePower
  refine tri8_divided_strict (fun t =>
    ((hd t).hasDerivAt.rpow_const (Or.inl (hp' t).ne')).differentiableAt) hab hbc hac ?_
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (h2 t).continuousAt.continuousWithinAt)
  intro t ht
  rw [(h2 t).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr ha) (rpow_pos_of_pos (hp' t) _)) (h t (interior_subset ht))

theorem tri8_high (hp : Law p) (hi : 0 < p i) (ha : 24/17 ≤ α)
    (hab : b ≤ v i) (hbc : c ≤ b) (hac : c < v i) :
    0 < divided (scorePower p v α) (v i) b - divided (scorePower p v α) b c := by
  apply tri8_curvature_test hp (by linarith only [ha]) hab hbc hac
  intro t ht
  let k := deriv (gaussianJ p v) t / gaussianJ p v t
  have he : deriv (gaussianJ p v) t = k*gaussianJ p v t :=
    (div_mul_cancel₀ _ (gaussianJ_pos hp v _).ne').symm
  have h := strong_quad_integral hp hi ht.2 k
  rw [he] at h ⊢
  linarith only [mul_pos h (gaussianJ_pos hp v t),
    mul_le_mul_of_nonneg_right ha (sq_nonneg (k*gaussianJ p v t))]

theorem tri8_range (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hne : i ≠ j) (hne' : j ≠ k) (hab : v j ≤ v i) (hbc : v k ≤ v j) (hac : v k < v i)
    (l : Fin n) (hl : 0 < p l) : v k ≤ v l ∧ v l ≤ v i := by
  have hne'' : i ≠ k := fun e => hac.ne (congrArg v e.symm)
  have hs : ({i,j,k} : Finset (Fin n)) ⊆ positiveSupport p := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_positiveSupport.mpr hi
    · exact mem_positiveSupport.mpr hj
    exact mem_positiveSupport.mpr hk
  have he : ({i,j,k} : Finset (Fin n)) = positiveSupport p :=
    Finset.eq_of_subset_of_card_le hs (by simp [hn,hne,hne',hne''])
  have hl' := mem_positiveSupport.mpr hl
  rw [← he] at hl'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl'
  rcases hl' with rfl|rfl|rfl
  · exact ⟨hac.le,le_rfl⟩
  · exact ⟨hbc,hab⟩
  exact ⟨le_rfl,hac.le⟩

theorem tri8_inner (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hne : i ≠ j) (hne' : j ≠ k) (hab : v j ≤ v i) (hbc : v k ≤ v j) (hac : v k < v i)
    (hg : 2*(v i-v k) ≤ α-triadOrder) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  rcases le_total (24/17) α with ha|ha
  · exact tri8_high hp hi ha hab hbc hac
  have hα : triadOrder < α := by linarith only [hg,hac]
  have h := tri8_range hn hi hj hk hne hne' hab hbc hac
  apply tri8_curvature_test hp (by linarith only [hα,triad_interval.1]) hab hbc hac
  intro t ht
  obtain ⟨hJ,hS,hQ⟩ := tri8_compare hp hn h t
  rw [show t-v i = -(v i-t) by ring] at hJ hQ
  exact tri8_sign hα (by linarith only [ha]) (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)
    (by linarith only [hg]) hJ hS hQ (gaussianJ_deriv_pos hp v t) (gaussianJ_second_pos hp v t)

end Selection
