import Run18OrderPeakStrict

/-! A constant lower tail maximizes every interpolation function in the required range, giving the full comparison with any sorted competitor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable [NeZero n]

theorem ordpeak18_spread (ha : 1 < a) (hp : Law p) (hq : Law q)
    (hs : Antitone p) (hb : ordpeak18Flat q b)
    (he : entropy a p = entropy a q) (hne : p ≠ q) : Orbit12Spread p q := by
  have hl := ordpeak18_strict ha hp hq hb he hne
  have hm (i : Fin n) : b ≤ q i := by
    by_cases hi : i = 0
    · rw [hi]; exact hb.2.1.le
    exact (hb.2.2 i hi).ge
  have ht : b < p 0 := orbit12_under hp hq hs hl (fun i hi => (hi.not_le (hm i)).elim)
  refine ⟨hp,hq,hl,b,hb.1,ht,?_⟩
  intro F h₁ h₂ h₃
  have hz := h₃ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hl.le) hl
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0,Finset.mem_univ _,hz⟩
  by_cases hi : i = 0
  · subst i
    exact hz.le
  rw [hb.2.2 i hi]
  exact orbit12_interp_peak hb.1 ht h₁ h₂ (hp.1 i) (hs (orbit12_zero_le i))

end Selection
