import Cap10Mass
import Cap10Bound

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

/-- Center the increasing tilt at the unique zero of the base score.
This avoids differentiating the tilt, even at an atom of its Stieltjes measure. -/
theorem cap10_score {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) (hb : BddAbove (range p)) :
    0 ≤ cap10Int x p (fun t => millsL t-gaussianOmega (t-x)) := by
  let g := fun t => millsL t-gaussianOmega (t-x)
  have hg : Pg9 g := pg9_L.sub (pg9_shift x)
  have hm : Monotone g := fun a b h =>
    sub_le_sub (millsL_strict.monotone h) (gaussianOmega_strictAnti.antitone (sub_le_sub_right h x))
  have h0 : g 0 ≤ 0 := sub_nonpos.mpr (by
    rw [millsL,zero_add]
    exact gaussianOmega_strictAnti.antitone (sub_le_self 0 hx))
  have h1 : 0 ≤ g x := sub_nonneg.mpr (by
    rw [sub_self]
    simpa [millsL] using millsL_strict.monotone hx)
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc hx hg.1.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g x) from ⟨h0,h1⟩)
  have hu := (cap10_int hx (p := fun _ => 1) monotone_const (fun _ => zero_le_one)
    ⟨1,by rintro _ ⟨t,rfl⟩;exact le_rfl⟩ hg).mul_const (p a)
  have hh := integral_mono hu (cap10_int hx hp hn hb hg) (fun t => by
    have ht : g t * p a ≤ g t * p t := by
      rcases le_total a t with h|h
      · exact mul_le_mul_of_nonneg_left (hp h) (ha.symm.trans_le (hm h))
      exact mul_le_mul_of_nonpos_left (hp h) ((hm h).trans_eq ha)
    change osc9Density x (fun _ => 1) t * g t * p a ≤ osc9Density x p t * g t
    rw [osc9Density,osc9Density,mul_one,mul_assoc _ (g t),mul_assoc _ (p t),mul_comm (p t)]
    exact mul_le_mul_of_nonneg_left ht (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le)
  have he : (∫ t, osc9Density x (fun _ => 1) t * g t) = 0 := cap10_kernel hx
  rw [integral_mul_right,he,zero_mul] at hh
  exact hh

theorem Cap10Law.x_le {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) : x ≤ 10 := by
  have hi := cap10_int h.offset h.mono h.nn h.bdd pg9_L
  have hd := cap10_density_int h.offset h.mono h.nn h.bdd
  have he := cap10_score h.offset h.mono h.nn h.bdd
  have hg := pg9_L.sub (pg9_shift x)
  have hf := cap10_int h.offset h.mono h.nn h.bdd hg
  have hb : (∫ t, osc9Density x p t * (millsL t-gaussianOmega (t-x))) ≤
      ∫ t, 2 * (osc9Density x p t * millsL t) - osc9Density x p t*x := by
    apply integral_mono hf ((hi.const_mul 2).sub (hd.mul_const x))
    intro t
    have ht : millsL t-gaussianOmega (t-x) ≤ 2*millsL t-x := by
      have hh := millsL_pos (t-x)
      unfold millsL at hh ⊢
      linarith only [hh,gaussianOmega_pos t]
    exact (mul_le_mul_of_nonneg_left ht (cap10_nn x h.nn t)).trans_eq (by simp only [Pi.sub_apply]; ring)
  rw [integral_sub (hi.const_mul 2) (hd.mul_const x),integral_mul_left,integral_mul_right,
    h.mass] at hb
  have hc := h.cap
  unfold cap10M cap10Int at hc
  unfold cap10Int at he
  linarith only [he,hb,hc]

end Selection
