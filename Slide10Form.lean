import Slide10Kernel
import Cap10Opt

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def slide10P (p : ℝ → ℝ) (x k d r : ℝ) :=
  {t | cap10Free p t}.indicator
    (fun t => exp (k*osc9Z x t+d) * (1+r*slide10H x t))

theorem slide10_free {p : ℝ → ℝ} {t u : ℝ} (ht : cap10Free p t) (h : t ≤ u) :
    cap10Free p u := by
  obtain ⟨v,hv,hw⟩ := ht
  exact ⟨v,hv.trans_le h,hw⟩

theorem slide10_linear {S : Set ℝ} (hs : Convex ℝ S) {k : ℝ} (hk : 0 ≤ k) (d : ℝ) :
    ConcaveOn ℝ S (fun z => k*z+d) ∧ MonotoneOn (fun z => k*z+d) S ∧
    ConcaveOn ℝ S (fun z => k*z+d+k*(-z)) ∧ MonotoneOn (fun z => k*z+d+k*(-z)) S := by
  have he : (fun z : ℝ => k*z+d+k*(-z)) = fun _ => d := by funext z;ring
  rw [he]
  refine ⟨⟨hs,?_⟩,fun a _ b _ hab => add_le_add (mul_le_mul_of_nonneg_left hab hk) le_rfl,
    ⟨hs,?_⟩,fun _ _ _ _ _ => le_rfl⟩
  all_goals
    intro a _ b _ u v _ _ hu
    simp only [smul_eq_mul]
    linarith only [congrArg (fun w => w*d) hu]

theorem slide10_form (p : ℝ → ℝ) (x k d : ℝ) {r : ℝ} (hr : 0 ≤ r) (hk : r ≤ k) :
    Monotone (slide10P p x k d r) ∧ (∀ t, 0 ≤ slide10P p x k d r t) ∧
    Cap10Bend x (slide10P p x k d r) := by
  let q := slide10P p x k d r
  let F := fun z => k*z+d+log (1+r*(-z))
  have he (t : ℝ) (ht : cap10Free p t) :
      0 < q t ∧ log (q t) = F (osc9Z x t) := by
    have ha := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr (slide10_pos x t))
    unfold q slide10P
    rw [indicator_of_mem (show t ∈ {u | cap10Free p u} from ht)]
    refine ⟨mul_pos (exp_pos _) ha,?_⟩
    rw [log_mul (exp_pos _).ne' ha.ne',log_exp]
    rfl
  have hz (t : ℝ) (ht : ¬ cap10Free p t) : q t = 0 :=
    indicator_of_not_mem (show t ∉ {u | cap10Free p u} from ht) _
  have hn (t : ℝ) : 0 ≤ q t := by
    by_cases hv : cap10Free p t
    · exact (he t hv).1.le
    exact (hz t hv).ge
  obtain ⟨hf,hm,hg,ho⟩ := slide10_linear (convex_Iic (0:ℝ)) (hr.trans hk) d
  obtain ⟨hc,hu⟩ := var9_feasible (H := fun z => -z) hr hk
    (fun _ h0 => neg_nonneg.mpr h0) hf hm hg ho
  have hb (t : ℝ) : osc9Z x t ∈ Iic (0:ℝ) := neg_nonneg.mp (slide10_pos x t)
  refine ⟨?_,hn,?_⟩
  · intro a b hab
    by_cases h0 : cap10Free p a
    · have h1 := slide10_free h0 hab
      apply (log_le_log_iff (he a h0).1 (he b h1).1).mp
      rw [(he a h0).2,(he b h1).2]
      exact hu (hb a) (hb b) ((osc9_zmono x).monotone hab)
    exact (hz _ h0).trans_le (hn b)
  apply cap10_bend (f := F)
  · rintro t ⟨u,hu',h0⟩
    exact (he t (slide10_free (t := u) (by
      by_contra hh
      exact h0.ne' (hz _ hh)) hu'.le)).2
  exact hc.subset (by rintro _ ⟨t,rfl,_⟩;exact hb t) (cap10_convex _ _)

end Selection
