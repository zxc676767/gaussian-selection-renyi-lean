import Triad11CoreBox
import Triad11CoreHigh
import Triad11Narrow

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y a b c t : ℝ}

set_option maxHeartbeats 600000 in
theorem triad11_four_core (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (ht : |t| ≤ 0.0003) :
    Triad11Four (triad11Sym a b c) t := by
  obtain ⟨hu,hv⟩ := triad11_core_high hz hr ht
  obtain ⟨hq,hr'⟩ := (triad11_seed hz hr).ratios
  obtain ⟨hd,hf⟩ := triad11_small_drift hz hr (ht.trans (by norm_num))
  apply triad11_core_box
  · refine cert8_bracket (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hq.1,hq.2,(abs_le.mp hd).1,(abs_le.mp hd).2,ht])
  · refine cert8_bracket (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hr'.1,hr'.2,(abs_le.mp hf).1,(abs_le.mp hf).2,ht])
  · refine cert8_bracket (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hu.1,hu.2])
  refine cert8_bracket (by norm_num) ?_ ?_
  all_goals (push_cast; linarith only [hv.1,hv.2])

theorem triad11_four_translate {J : ℝ → ℝ} {m : ℝ}
    (h : Triad11Four J (t-m)) : Triad11Four (fun z => J (m+z)) t := by
  have hD (F : ℝ → ℝ) : deriv (fun z => F (m+z)) = fun z => deriv F (m+z) :=
    funext (deriv_comp_const_add F m)
  simpa only [Triad11Four,triad11Q,triad11R,triad11U,triad11V,triad11Jet,
    triad11J5,triad11J4,triad11J3,hD,show -(t-m) = m+ -t by ring] using h

theorem triad11_four_center (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ 0.006)
    (ht : |t-(2*x+y)/3| ≤ 0.0003) : Triad11Four (triad11Integral x y) t := by
  let m := (2*x+y)/3
  have h0 : m+(m-x)+(m-(x+y)) = 0 := by unfold m; ring
  have h1 : m^2+(m-x)^2+(m-(x+y))^2 ≤ 0.000024 := by
    unfold m
    linarith only [pow_le_pow_left₀ (add_nonneg hx hy) hl 2,mul_nonneg hx hy]
  rw [triad11_recenter (m := m) rfl]
  exact triad11_four_translate (triad11_four_core h0 h1 ht)

theorem triad11_four_inner (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ 0.00045)
    (ht : t ∈ Icc (0:ℝ) (x+y)) : Triad11Four (triad11Integral x y) t := by
  apply triad11_four_center hx hy (hl.trans (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [hx,hy,hl,ht.1,ht.2]

end Selection
