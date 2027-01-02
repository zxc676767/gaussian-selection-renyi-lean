import Run18WideIndexBase
import Run18CenterLawScale
import Run18RareTail

/-! A positive normalized tail fixes the leading contribution of the reference threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideindex18_rare (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < s)
    (hs : Tendsto (fun i => g i / centerlaw18R (b i)) F (𝓝 s)) :
    Tendsto (fun i => rare18L (g i) / √(centerlaw18K (b i))) F (𝓝 (√2)) := by
  have hk := centerlaw18_escape hb
  have ht := (hs.log hp.ne').mul (tendsto_inv_atTop_zero.comp hk)
  rw [mul_zero] at ht
  have hv := ((ht.sub_const 1).const_mul (-2)).sqrt
  rw [show (-2:ℝ)*(0-1) = 2 by norm_num] at hv
  refine hv.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),hs.eventually (lt_mem_nhds hp)]
    with i hi hg
  have hr := centerlaw18_radius (b i)
  have hn : 0 < g i := (div_pos_iff_of_pos_right hr).mp hg
  change √(-2*(log (g i / centerlaw18R (b i))*(centerlaw18K (b i))⁻¹-1)) = _
  rw [log_div hn.ne' hr.ne',centerlaw18R,log_exp,rare18L,←sqrt_div' _ hi.le]
  congr 1
  field_simp

end Selection
