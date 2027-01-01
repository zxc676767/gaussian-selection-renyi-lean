import Run18GiniLevel
import Run18RareRate

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b h : ι → ℝ}

theorem gini18_charge
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 0))
    (hs : ∀ᶠ i in l, Gini18Level (b i) (h i)) :
    Tendsto (fun i => rare18Q (b i) (h i)/(b i*h i)) l (𝓝 1) := by
  have hz : Tendsto (fun i => b i*h i) l (𝓝 0) := by
    have he := ht.div_const 2
    rw [zero_div] at he
    apply he.congr'
    exact Eventually.of_forall fun i => by unfold floor18T; ring
  have hh := hz.const_add 1
  rw [add_zero] at hh
  have he := (tendsto_const_nhds (x := (1:ℝ))).div hh one_ne_zero
  rw [div_one] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
  · filter_upwards [hs] with i hi
    change 1/(1+b i*h i) ≤ rare18Q (b i) (h i)/(b i*h i)
    rw [le_div_iff₀ (mul_pos hi.order.1 hi.level),div_mul_eq_mul_div,one_mul]
    exact (rare18_charge hi.order.1 hi.level).2.1
  exact hs.mono fun i hi => (div_le_one (mul_pos hi.order.1 hi.level)).mpr
    (rare18_charge hi.order.1 hi.level).2.2

theorem gini18_convert {b h : ℝ} (s : Gini18Level b h) (w : ℝ) :
    race18Z b h w * (rare18Q b h/(b*h)) = w/(h*√b) := by
  have hb := s.order.1
  have hh := s.level
  have hs := sqrt_pos.mpr hb
  have hq := (rare18_charge hb hh).1
  rw [race18Z,← mul_div_assoc,div_mul_cancel₀ _ hq.ne']
  field_simp
  linarith only [congrArg (fun y => w*h*y) (sq_sqrt hb.le)]

end Selection
