import Run18TailAnswerStrict
import Run18FillCount
import Run18LimitPeakCount

/-! Positivity of the explicit range coefficient, also at transitions. -/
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

def tailans18Coeff (c : ℕ) (m : ℝ) :=
  tailtay18C * ((if m ≤ splitgain18Threshold c then
    ((c:ℝ)+1)*shiftpair18F (m/((c:ℝ)+1))
    else shiftpair18F (splitgain18Big c m)+c*shiftpair18F (1/splitgain18Big c m)) -
    m*(rung18P m (rung18Index (c+1) m)+1))

theorem tailans18_pos (hc : 1 ≤ c) (hp : 0 < m) : 0 < tailans18Coeff c m := by
  obtain ⟨⟨v,hv,he⟩,hl⟩ := fill18_value_exact (d:=c+1) hp
  obtain ⟨⟨w,hw,hf⟩,hu⟩ := limitpeak18_value hc hp
  have h1 : IsMinOn shiftpair18Cost (shiftpair18Set (c+1) m) v :=
    isMinOn_iff.mpr fun y hy => he.trans_le (hl ⟨y,hy,rfl⟩)
  have h2 : IsMaxOn shiftpair18Cost (shiftpair18Set (c+1) m) w :=
    isMaxOn_iff.mpr fun y hy => (hu ⟨y,hy,rfl⟩).trans_eq hf.symm
  rw [tailans18Coeff,←he,←hf]
  exact mul_pos tailunif18_pos (sub_pos.mpr
    (tailans18_distinct (v:=v) (w:=w) hc hp ⟨hv,h1⟩ ⟨hw,h2⟩))

end Selection
