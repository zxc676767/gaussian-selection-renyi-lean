import Run18SplitGainMass
import Run18SplitGainEdges

/-! The larger quadratic root, with the double-root case retained. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

def splitgain18Big (c m : ℝ) := (m+√(m^2-4*c))/2

theorem splitgain18_big (hc : 1 ≤ c) (hm : 2*√c ≤ m) :
    √c ≤ splitgain18Big c m ∧ splitgain18M c (splitgain18Big c m) = m := by
  have hp := zero_lt_one.trans_le hc
  have h0 := sqrt_pos.mpr hp
  have ht : √c ≤ splitgain18Big c m := by
    unfold splitgain18Big
    linarith only [hm,sqrt_nonneg (m^2-4*c)]
  have hh : 0 ≤ m^2-4*c := by
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2*√c) hm 2
    rw [mul_pow,sq_sqrt hp.le] at hl
    linarith only [hl]
  have he : splitgain18Big c m ^ 2+c = m*splitgain18Big c m := by
    unfold splitgain18Big
    linarith only [sq_sqrt hh]
  refine ⟨ht,?_⟩
  have hb := h0.trans_le ht
  rw [splitgain18M,← mul_div_assoc,mul_one,add_comm (splitgain18Big c m),← eq_sub_iff_add_eq,div_eq_iff hb.ne']
  linarith only [he]

theorem splitgain18_identify (hc : 1 ≤ c) (ht : √c ≤ t) (he : splitgain18M c t = m) :
    2*√c ≤ m ∧ t = splitgain18Big c m := by
  have hm := splitgain18_mass_strict hc
  have hs := hm.monotoneOn (mem_Ici.mpr (le_refl √c)) (mem_Ici.mpr ht) ht
  rw [splitgain18_bottom hc,he] at hs
  obtain ⟨hp,hq⟩ := splitgain18_big hc hs
  exact ⟨hs,hm.injOn (mem_Ici.mpr ht) (mem_Ici.mpr hp) (he.trans hq.symm)⟩

end Selection
