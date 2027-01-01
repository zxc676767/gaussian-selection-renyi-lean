import Shift15Limit

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem shift15_p_x (x b : ℝ) : HasDerivAt (fun r => tri8Prob r b) (tri8Weight x b) x := by
  simpa using shift15_p 0 b 1 0 x

theorem shift15_e_x (x b : ℝ) : HasDerivAt (fun r => tri8Weight r b)
    (-x/2*tri8Weight x b-shift15R x b) x := by
  simpa [sub_eq_add_neg] using shift15_e 0 b 1 0 x

theorem shift15_f_x (x b : ℝ) : HasDerivAt (fun r => tri8Weight b r)
    (2*shift15R x b) x := by
  simpa [shift15_r_swap b x] using shift15_e b 0 0 1 x

theorem shift15_left {a : ℝ} {f g : ℝ → ℝ}
    (hg : Tendsto g atBot (𝓝 0)) (hb : ∀ x, g x ≤ f x)
    (hd : ∀ x, ∃ v, HasDerivAt f v x ∧ (x ≤ a → 0 ≤ v)) : 0 ≤ f a := by
  have hm : MonotoneOn f (Iic a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic a)
    · exact fun x _ => (hd x).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hd x).choose_spec.1.deriv]
    exact (hd x).choose_spec.2 (show x ∈ Iic a from interior_subset hx)
  exact le_of_tendsto hg ((eventually_le_atBot a).mono fun x hx =>
    (hb x).trans (hm hx (le_refl a) hx))

theorem shift15_cross (a b : ℝ) :
    tri8Weight a b*tri8Weight b a ≤ 2*shift15R a b*tri8Prob a b := by
  let k := 2*shift15M a b
  let f := fun x => k*tri8Prob x b-tri8Weight b x
  have ht := ((shift15_p_left b).const_mul k).sub (shift15_e_left b)
  rw [mul_zero,sub_zero] at ht
  have he : 0 ≤ f a := by
    apply shift15_left (g := f) ht (fun _ => le_rfl)
    intro x
    refine ⟨_,((shift15_p_x x b).const_mul k).sub (shift15_f_x x b),fun hx => ?_⟩
    dsimp only [k,shift15R]
    linarith only [mul_le_mul_of_nonneg_left (shift15_mono hx b).1 (shift15_pos x b).le]
  dsimp only [f,k] at he
  unfold shift15R
  linarith only [mul_nonneg (shift15_pos a b).le he]

theorem shift15_row (a b : ℝ) :
    (-a/2*tri8Weight a b+shift15R a b)*tri8Prob a b ≤
      tri8Weight a b*(tri8Weight a b+tri8Weight b a) := by
  let k := -(a/2)+shift15M a b
  let f := fun x => tri8Weight x b+tri8Weight b x-k*tri8Prob x b
  have ht := (shift15_e_left b).sub ((shift15_p_left b).const_mul k)
  rw [mul_zero,sub_zero] at ht
  have he : 0 ≤ f a := by
    apply shift15_left ht (fun x => by dsimp only [f]; linarith only [shift15_pos x b])
    intro x
    refine ⟨_,((shift15_e_x x b).add (shift15_f_x x b)).sub
      ((shift15_p_x x b).const_mul k),fun hx => ?_⟩
    dsimp only [k,shift15R]
    linarith only [mul_le_mul_of_nonneg_right (shift15_mono hx b).2 (shift15_pos x b).le]
  dsimp only [f,k] at he
  unfold shift15R
  linarith only [mul_nonneg (shift15_pos a b).le he]

end Selection