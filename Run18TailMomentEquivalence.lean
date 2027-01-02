import Run18TailMomentRecover
import Run18TailMomentLimit

/-! Exact equivalence between limits of power sums and tail scales. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

theorem tailmoment18_invert (hp : 0 < m) (hw : w ≤ 1) :
    (tailmoment18Mass m w-m*centerlaw18L)/
      (tailmoment18Mass m w*exp (-horizon18Z)) = w := by
  have hd := tailmoment18_positive hw
  have hv : 0 < tailmoment18Mass m w := div_pos (mul_pos hp centerlaw18_pos) hd
  rw [div_eq_iff (mul_pos hv (exp_pos _)).ne']
  have he : tailmoment18Mass m w*tailmoment18D w = m*centerlaw18L :=
    div_mul_cancel₀ _ hd.ne'
  rw [tailmoment18D] at he
  linarith only [he]

theorem tailmoment18_iff (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hs : ∀ᶠ i in F, TailMoment18 (b i) (f i) (X i) (W i)) (hw : w ≤ 1) :
    Tendsto W F (𝓝 w) ↔
      Tendsto (fun i => X i/centerlaw18R (b i)) F (𝓝 (tailmoment18Mass m w)) := by
  refine ⟨tailmoment18_limit hp hb hm hs hw,fun ht => ?_⟩
  have hv : 0 < tailmoment18Mass m w :=
    div_pos (mul_pos hp centerlaw18_pos) (tailmoment18_positive hw)
  have hl := tailmoment18_recover hv hb hm hs ht
  rwa [tailmoment18_invert hp hw] at hl

theorem tailmoment18_one (m : ℝ) : tailmoment18Mass m 1 = m := by
  rw [tailmoment18Mass,tailmoment18D,one_mul]
  exact mul_div_cancel_right₀ _ centerlaw18_pos.ne'

end Selection
