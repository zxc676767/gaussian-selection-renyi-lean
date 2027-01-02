import Run18TailAnswerLimit
import Run18FillCount

/-! The limiting minimum is a direct formula at the winning
integer index, including lower transitions. -/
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

theorem tailans18_min (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => tailans18Z false n (b i) (f i)) F
      (𝓝 (tailtay18C * (m*(rung18P m (rung18Index n m)+1)))) := by
  obtain ⟨⟨v,hv,he⟩,hl⟩ := fill18_value_exact (d:=n) hp
  have ho : IsMinOn shiftpair18Cost (shiftpair18Set n m) v := by
    apply isMinOn_iff.mpr
    intro w hw
    exact he.trans_le (hl ⟨w,hw,rfl⟩)
  have ht := tailans18_limit (upper:=false) (w:=v) hp hb hm ⟨hv,ho⟩
  rwa [he] at ht

end Selection
