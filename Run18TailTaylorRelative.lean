import Run18TailTaylorScale
import Run18TailTaylorBounded

/-! Exact path representation when the increment is small compared
with the center. The quadratic coefficient has a nonzero limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


variable {g a c : ι → ℝ} {M v : ℝ}

theorem tailtay18_between (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => g i / centerlaw18K (b i)) F (𝓝 0))
    (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => tailtay18B (b i) (centerlaw18K (b i)+c i*g i)) F (𝓝 tailtay18C) := by
  have hh : ∀ᶠ i in F, |c i| ≤ 1 := Eventually.of_forall fun i => by
    rw [abs_of_pos (hc i).1]
    exact (hc i).2.le
  have ht := tailtay18_mul_zero hh hg
  simp only [← mul_div_assoc] at ht
  exact (centererr18_limit hb (tailtay18_shift hb (g := fun i => c i * g i) ht)).div_const 2

theorem tailtay18_path (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => g i / centerlaw18K (b i)) F (𝓝 0)) :
    ∃ q : ι → ℝ, Tendsto q F (𝓝 tailtay18C) ∧
      ∀ᶠ i in F, tailtay18T (b i) (g i) =
        g i * tailtay18A (b i) + (g i)^2 * q i := by
  choose d hd he using fun i => tailtay18_pick (b i) (g i)
  refine ⟨_,tailtay18_between hb hg hd,?_⟩
  have ht := (tailtay18_shift hb hg).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),ht] with i hi hk hh
  exact he i ⟨hi,hk,(div_pos_iff_of_pos_right hk).mp hh⟩

end Selection
