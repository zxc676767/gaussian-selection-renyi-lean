import Triad11Normal

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def triad11GPlus := triad11Quadratic sharp10D sharp10E (deriv sharp10E)
def triad11GMinus := triad11Quadratic (fun s => 1/3-sharp10D s)
  (fun s => -sharp10E s) (fun s => -deriv sharp10E s)

theorem triad11_full (s : ℝ) : triad11GPlus s+triad11GMinus s = triad11Upper s := by
  unfold triad11GPlus triad11GMinus triad11Upper triad11Quadratic
  ring

theorem triad11_control_F :
    (∀ s, |s| ≤ 1/4 → triad11GPlus s ≤ 1.32) ∧
    (∀ s, |s| ≤ 1/4 → triad11GMinus s ≤ 1.32) ∧
    ConvexOn ℝ univ triad11GPlus ∧ ConvexOn ℝ univ triad11GMinus := by
  have hp := triad11_center_pair.1.bounds triad11_Dderiv triad11_Ederiv
  have hm := triad11_center_pair.2.bounds
    (D := fun s => -sharp10E s) (E := fun s => -deriv sharp10E s)
    (fun s => (triad11_Dderiv s).const_sub (1/3)) (fun s => (triad11_Ederiv s).neg)
  refine ⟨?_,?_,hp.2,hm.2⟩
  · intro s hs
    have h0 : 0 ≤ triad11GMinus s := (hm.1 s).2
    linarith only [h0,triad11_full s,triad11_upper_bound hs]
  intro s hs
  have h0 : 0 ≤ triad11GPlus s := (hp.1 s).2
  linarith only [h0,triad11_full s,triad11_upper_bound hs]

theorem triad11_sample_F :
    ∃ v ∈ Icc (0:ℝ) 0.00033, triad11GPlus v ≤ 0.628 ∧ triad11GMinus v ≤ 0.379 := by
  obtain ⟨a,b,_,hb,_,v,hv,he⟩ := triad11_interpolation triad11_E_diff
  have hv' : |v| ≤ 0.004 := by rw [abs_of_pos hv.1];linarith only [hv.2]
  have hm := triad11_local_center hv'
  have h1 := triad11_tiny_exp hv'
  have h2 : 0.6212 ≤ deriv sharp10E v+6*v*sharp10E v+(3+9*v^2)*sharp10D v := by
    linarith only [hb.1,he,hm.1]
  have h3 : deriv sharp10E v+6*v*sharp10E v+(3+9*v^2)*sharp10D v ≤ 0.6272 := by
    linarith only [hb.2,he,hm.2]
  have h4 : 0.6212 ≤ triad11GPlus v := by
    unfold triad11GPlus triad11Quadratic
    exact h2.trans (le_mul_of_one_le_left (by linarith only [h2]) h1.1)
  have h5 : triad11Upper v ≤ 1.0001 := by
    have h6 : 1+3*v^2 ≤ 1.00001 := by linarith only [pow_le_pow_left₀ hv.1.le hv.2.le 2]
    exact (mul_le_mul h1.2 h6 (by positivity) (by norm_num)).trans (by norm_num)
  refine ⟨v,Ioo_subset_Icc_self hv,?_,by linarith only [h4,h5,triad11_full v]⟩
  exact (mul_le_mul h1.2 h3 (by linarith only [h2]) (by norm_num)).trans (by norm_num)

theorem triad11_D5_local {s : ℝ} (hs : |s| ≤ 0.004) :
    deriv sharp10E s ∈ Icc (-0.142:ℝ) (-0.098) := by
  obtain ⟨v,hv,hp,hm⟩ := triad11_sample_F
  obtain ⟨bp,bm,cp,cm⟩ := triad11_control_F
  have h1 := triad11_secant_box cp bp hv (by norm_num : (0.379:ℝ) ≤ 0.628) hp hs
  have h2 := triad11_secant_box cm bm hv le_rfl hm hs
  have h3 := triad11_tiny_exp hs
  have h4 : 1 ≤ triad11Upper s :=
    one_le_mul_of_one_le_of_one_le h3.1 (le_add_of_nonneg_right (by positivity))
  have h5 : 0.60368 ≤ triad11GPlus s := by linarith only [h2,h4,triad11_full s]
  let R := deriv sharp10E s+6*s*sharp10E s+(3+9*s^2)*sharp10D s
  change 0.60368 ≤ exp (3*s^2/2)*R at h5
  change exp (3*s^2/2)*R ≤ 0.628+0.01732 at h1
  have h6 : 0.6035 ≤ R := by
    apply le_of_mul_le_mul_left _ (exp_pos (3*s^2/2))
    linarith only [h3.2,h5]
  have h7 : R ≤ 0.6454 := by
    apply le_of_mul_le_mul_left _ (exp_pos (3*s^2/2))
    linarith only [h3.1,h1]
  have hx := triad11_local_center hs
  unfold R at h6 h7
  constructor <;> linarith only [h6,h7,hx.1,hx.2]

end Selection
