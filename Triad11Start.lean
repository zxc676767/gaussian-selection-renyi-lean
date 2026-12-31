import Triad11Shift

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y L R : ℝ} {f d e g : ℝ → ℝ}

theorem triad11_moveC (hx : 0 < x) (hy : 0 < y) (hf : f 0 = 0)
    (hc : ∀ z ∈ Icc (-x) y, ContinuousAt f z)
    (hd : ∀ z ∈ Ioo (-x) y, HasDerivAt f (d z) z)
    (hb : triad11Bent x y L R (dslope f 0) 0 1) :
    Triad11Tilt x y L R d := by
  have hi : (0:ℝ) ∈ Ioo (-x) y := ⟨neg_neg_of_pos hx,hy⟩
  have ha := Ioo_subset_Icc_self hi
  let F := fun z t : ℝ => t * dslope f 0 (t*z)
  have hP (z) (hz : z ∈ Icc (-x) y) :
      F z 0 = 0 ∧ F z 1 = dslope f 0 z ∧ ContinuousOn (F z) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (F z) (1*d (triad11Along 0 t z)) t := by
    refine ⟨by simp [F],by simp [F],?_,?_⟩
    · intro t ht
      have h : t*z ∈ Icc (-x) y := by simpa [triad11Along] using triad11_along ha hz ht
      have hd' : ContinuousAt (dslope f 0) (t*z) := by
        rcases eq_or_ne (t*z) 0 with h0|h0
        · rw [h0]
          exact continuousAt_dslope_same.mpr (hd _ hi).differentiableAt
        exact (continuousAt_dslope_of_ne h0).mpr (hc _ h)
      exact ((continuousAt_id : ContinuousAt (fun t : ℝ => t) t).mul
        (hd'.comp (f := fun u : ℝ => u*z) (continuousAt_id.mul (show ContinuousAt (fun _ : ℝ => z) t from continuousAt_const)))).continuousWithinAt
    intro t ht
    have h : t*z ∈ Ioo (-x) y := by
      convert triad11_interior hz hi (show 1-t ∈ Ioo (0:ℝ) 1 by
        constructor <;> linarith only [ht.1,ht.2]) using 1
      unfold triad11Along
      ring
    simp only [triad11Along,sub_zero,zero_add,one_mul]
    exact triad11_ds_path (hd _ h) hf
  obtain ⟨t,ht,hh⟩ := triad11_lift hb ha
    (show 0-1*x ∈ Icc (-x) y by simpa using left_mem_Icc.mpr (hi.1.trans hi.2).le)
    (show 0+1*y ∈ Icc (-x) y by simpa using right_mem_Icc.mpr (hi.1.trans hi.2).le)
    (fun _ _ => zero_lt_one) hP
  simp only [triad11Along,sub_zero,mul_zero,zero_add,mul_one] at hh
  exact ⟨0,t,ht,by linarith only [mul_lt_mul_of_pos_right ht.2 hx],
    by linarith only [mul_lt_mul_of_pos_right ht.2 hy],hh⟩

end Selection
