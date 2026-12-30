import Cap10DCT
import Cap10Left

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem Cap10Law.prob {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) :
    IsProbabilityMeasure (osc9Measure x p) :=
  cap10_prob h.offset h.mono h.nn h.bdd h.mass

theorem Cap10Law.pos {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) : 0 < cap10M x p := by
  letI := h.prob
  rw [cap10M,← cap10_convert x h.mono h.nn]
  exact (millsL_pos 0).trans_le (osc9_l_lower
    (Pg9.arg.integral h.offset h.mono h.nn h.bdd) (pg9_L.integral h.offset h.mono h.nn h.bdd)
    (osc9_center h.offset h.mono h.nn))

theorem cap10_closed {x : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {y B : ℝ} {q : ℝ → ℝ}
    (h : ∀ i, Cap10Law (x i) (p i)) (hb : ∀ i t, p i t ≤ B)
    (hy : Tendsto x atTop (𝓝 y)) (hq : ∀ t, Tendsto (fun i => p i t) atTop (𝓝 (q t))) :
    Cap10Law y q ∧ Tendsto (fun i => cap10D (x i) (p i)) atTop (𝓝 (cap10D y q)) := by
  have hm := cap10_moment_lim h hb hy hq pg9_L
  have hlaw : Cap10Law y q := by
    refine ⟨ge_of_tendsto hy (Eventually.of_forall fun i => (h i).offset),?_,?_,
      cap10_bend_lim h hy hq,?_,le_of_tendsto hm (Eventually.of_forall fun i => (h i).cap)⟩
    · intro a b hab
      exact le_of_tendsto_of_tendsto (hq a) (hq b) (Eventually.of_forall fun i => (h i).mono hab)
    · exact fun t => ge_of_tendsto (hq t) (Eventually.of_forall fun i => (h i).nn t)
    have he := cap10_moment_lim h hb hy hq (Pg9.cn 1)
    simp only [cap10Int,mul_one] at he
    have ht : (fun i => ∫ t, osc9Density (x i) (p i) t) = (fun _ => (1:ℝ)) :=
      funext fun i => (h i).mass
    rw [ht] at he
    exact tendsto_nhds_unique he tendsto_const_nhds
  refine ⟨hlaw,?_⟩
  have h2 := cap10_moment_lim h hb hy hq pg9_Q
  have h3 := cap10_moment_lim h hb hy hq pg9_R
  unfold cap10D osc9D cap10M
  exact (h3.add (hm.mul h2)).sub ((tendsto_const_nhds.mul (h2.pow 2)).div hm hlaw.pos.ne')

end Selection
