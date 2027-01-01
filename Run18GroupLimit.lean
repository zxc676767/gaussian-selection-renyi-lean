import Run18GroupScale
import Run18GroupRemove

/-! The scalar bound applies uniformly, including to sequences
of changing alphabets. The bound for the tail can be shared by
different laws in each dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {l : Filter ι} {a k R T : ι → ℝ} {L : ℝ}

theorem group18_residue (hk : Tendsto k l atTop)
    (hT : Tendsto (fun j => T j*k j) l (𝓝 0)) :
    Tendsto (fun j => T j*group18Scale (k j) + group18Error (k j) + barrier18C/k j)
      l (𝓝 0) := by
  have h := ((hT.mul (group18_scale.comp hk)).add (group18_decay.comp hk)).add
    ((tendsto_const_nhds (x := barrier18C)).div_atTop hk)
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
  change T j*k j*(group18Scale (k j)/k j) + group18Error (k j) + barrier18C/k j = _
  rw [mul_assoc, mul_div_cancel₀ _ hj.ne']

theorem group18_separate (hk : Tendsto k l atTop) (ha : Tendsto a l (𝓝 1))
    (hL : Tendsto (fun j => (a j-1)*k j) l (𝓝 L)) (hl : bin18Lambda < L)
    (hR : Tendsto (fun j => (a j-1)*R j) l (𝓝 0))
    (hT : Tendsto (fun j => T j*k j) l (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in l, ∀ m r : ℝ, δ ≤ m → r ≤ T j →
      r*group18Scale (k j) + group18Error (k j) + clip10U (barrier18Z (k j)) <
        (group18Slope (a j) (R j)*group18Scale (k j)-bin18Lambda)*m := by
  have hf := (group18_factor hk ha hL hR).sub_const bin18Lambda
  have hp := sub_pos.mpr hl
  have he := (group18_residue hk hT).eventually_lt (hf.mul_const δ) (mul_pos hp hd)
  filter_upwards [he,hk.eventually (eventually_ge_atTop 1),hk.eventually group18_eventually,
    hf.eventually (lt_mem_nhds hp)] with j hj h₁ h₂ h₃
  intro m r hm hr
  exact lt_of_le_of_lt (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hr h₂.le) le_rfl) (group18_clip h₁))
      (hj.trans_le (mul_le_mul_of_nonneg_left hm h₃.le))

end Selection
