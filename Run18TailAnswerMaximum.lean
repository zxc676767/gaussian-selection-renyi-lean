import Run18TailAnswerLimit
import Run18LimitPeakCount

/-! The limiting maximum is evaluated by the equal profile through
the transition and by the split profile above it. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {c : ℕ}

theorem tailans18_max (hc : 1 ≤ c) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => tailans18Z true (c+1) (b i) (f i)) F
      (𝓝 (tailtay18C * (if m ≤ splitgain18Threshold c then
        ((c:ℝ)+1)*shiftpair18F (m/((c:ℝ)+1))
      else shiftpair18F (splitgain18Big c m)+c*shiftpair18F (1/splitgain18Big c m)))) := by
  obtain ⟨⟨v,hv,he⟩,hl⟩ := limitpeak18_value hc hp
  have ho : IsMaxOn shiftpair18Cost (shiftpair18Set (c+1) m) v := by
    apply isMaxOn_iff.mpr
    intro w hw
    exact (hl ⟨w,hw,rfl⟩).trans_eq he.symm
  have ht := tailans18_limit (upper:=true) (w:=v) hp hb hm ⟨hv,ho⟩
  rwa [he] at ht

end Selection
