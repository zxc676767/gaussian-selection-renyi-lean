import Mix9Win

/-! The product of a forward exponential tilt and a reverse linear
tilt preserves both shape constraints, with the same removable part. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace Selection

def act9W (x t s K : ℝ) (H : ℝ → ℝ) (z : ℝ) :=
  exp (max (osc9Z x t-z) 0 * (-s)) * (1+s*K*H z)

theorem act9_feasible {S : Set ℝ} {f H : ℝ → ℝ} {s K D : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ K) (hd : s*K ≤ D) (hh : ∀ z ∈ S, 0 ≤ H z)
    (hf : ConcaveOn ℝ S f) (hm : MonotoneOn f S)
    (hc : ConcaveOn ℝ S (fun z => f z+D*H z)) (hn : MonotoneOn (fun z => f z+D*H z) S)
    (x t : ℝ) (ha : Pg9 (fun u => H (osc9Z x u))) :
    Pg9 (fun u => act9W x t s K H (osc9Z x u)) ∧
    (∀ z ∈ S, 0 < act9W x t s K H z) ∧
    ConcaveOn ℝ S (fun z => f z+log (act9W x t s K H z)) ∧
    MonotoneOn (fun z => f z+log (act9W x t s K H z)) S := by
  let E := fun z => max (osc9Z x t-z) 0 * (-s)
  have hp : Pg9 (fun u => exp (E (osc9Z x u))) := by
    apply (Pg9.cn 1).mono
    · exact Real.continuous_exp.comp ((var9_major x t).1.mul (continuous_const (y := -s)))
    intro u
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (neg_nonpos.mpr hs))
  have hl (z : ℝ) (hz : z ∈ S) : 0 < 1+s*K*H z :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hs hk) (hh z hz))
  have he (z : ℝ) (hz : z ∈ S) :
      f z+log (act9W x t s K H z) = f z+log (1+s*K*H z) + E z := by
    rw [act9W,log_mul (exp_pos _).ne' (hl z hz).ne',log_exp]
    unfold E
    ring
  obtain ⟨hg,ho⟩ := var9_feasible (mul_nonneg hs hk) hd hh hf hm hc hn
  refine ⟨hp.mul ((Pg9.cn 1).add ((Pg9.cn (s*K)).mul ha)),
    fun z hz => mul_pos (exp_pos _) (hl z hz),⟨hf.1,?_⟩,?_⟩
  · intro u hu v hv a b hab hbb hsum
    have ht := hg.2 hu hv hab hbb hsum
    simp only [he _ (hf.1 hu hv hab hbb hsum),he _ hu,he _ hv]
    simp only [E,smul_eq_mul] at ht ⊢
    have hi : max (osc9Z x t-(a*u+b*v)) 0 ≤
        a*max (osc9Z x t-u) 0 + b*max (osc9Z x t-v) 0 := by
      apply max_le
      · linarith only [congrArg (fun w => w*osc9Z x t) hsum,
          mul_le_mul_of_nonneg_left (le_max_left (osc9Z x t-u) 0) hab,
          mul_le_mul_of_nonneg_left (le_max_left (osc9Z x t-v) 0) hbb]
      exact add_nonneg (mul_nonneg hab (le_max_right _ _)) (mul_nonneg hbb (le_max_right _ _))
    linarith only [ht,mul_le_mul_of_nonneg_right hi hs]
  intro u hu v hv huv
  simp only [he _ hu,he _ hv]
  exact add_le_add (ho hu hv huv) (mul_le_mul_of_nonpos_right
    (max_le_max (sub_le_sub_left huv _) le_rfl) (neg_nonpos.mpr hs))

end Selection
