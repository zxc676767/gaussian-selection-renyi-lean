import Run18CrownActivate
import Run18ScanBelow

/-! Exact leading constant in the order threshold for maxima. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem crown18_bound {L : ℝ} (hl : bin18Lambda < L) :
    ∀ᶠ j : ℕ in atTop, barrier18K (j+3)*(ray18Tau (j+3)-1) ≤
      L + L/barrier18K (j+2) := by
  have hk := barrier18_K_limit.comp (tendsto_add_atTop_nat 2)
  filter_upwards [crown18_parameters hl,hk.eventually (eventually_ge_atTop 1)] with j hj hs
  have hp := sub_pos.mpr (ray18_positive (by omega : 2 < j+3))
  have hu := crown18_next (by omega : 2 < j+3) hs
  have hm := barrier18_K_pos (by omega : 1 < j+2)
  have h₁ : ray18Tau (j+3)-1 ≤ L/barrier18K (j+2) := by
    have hh := hj.1
    unfold crown18A at hh
    linarith only [hh]
  calc
    _ ≤ (barrier18K (j+2)+1)*(L/barrier18K (j+2)) :=
      mul_le_mul hu h₁ hp.le (by positivity)
    _ = _ := by rw [add_mul,one_mul,mul_div_cancel₀ _ hm.ne']

theorem crown18_above {U : ℝ} (hu : bin18Lambda < U) :
    ∀ᶠ j : ℕ in atTop, barrier18K (j+3)*(ray18Tau (j+3)-1) < U := by
  obtain ⟨L,hl,ht⟩ := exists_between hu
  have hk := barrier18_K_limit.comp (tendsto_add_atTop_nat 2)
  have hv := ((crown18_small L).comp hk).const_add L
  rw [add_zero] at hv
  filter_upwards [crown18_bound hl,hv.eventually (gt_mem_nhds ht)] with j hj hu'
  exact hj.trans_lt hu'

theorem crown18_limit :
    Tendsto (fun j : ℕ => barrier18K (j+3)*(ray18Tau (j+3)-1)) atTop (𝓝 bin18Lambda) := by
  exact tendsto_order.mpr ⟨fun _ hl => scan18_below hl,fun _ hu => crown18_above hu⟩

end Selection
