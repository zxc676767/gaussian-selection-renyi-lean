import Run18TailAnswerMinimum
import Run18TailAnswerMaximum

/-! The multiplier cancels exactly from the range of attainable
widths on each fixed fiber. -/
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

def tailans18Range (n : ℕ) (u h : ℝ) :=
  orbit11Answer true (n+1) (1+u) h - orbit11Answer false (n+1) (1+u) h

theorem tailans18_sub (n : ℕ) (u h : ℝ) :
    tailans18Z true n u h - tailans18Z false n u h =
      (√(centerlaw18K u))^3 * (tailans18Range n u h/centerlaw18R u) := by
  unfold tailans18Z tailans18Range
  ring

theorem tailans18_gap (hc : 1 ≤ c) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))^3 *
      (tailans18Range (c+1) (b i) (f i)/centerlaw18R (b i))) F
      (𝓝 (tailtay18C * ((if m ≤ splitgain18Threshold c then
        ((c:ℝ)+1)*shiftpair18F (m/((c:ℝ)+1))
        else shiftpair18F (splitgain18Big c m)+c*shiftpair18F (1/splitgain18Big c m)) -
        m*(rung18P m (rung18Index (c+1) m)+1)))) := by
  have ht := (tailans18_max hc hp hb hm).sub (tailans18_min (c+1) hp hb hm)
  rw [←mul_sub] at ht
  exact ht.congr' (Eventually.of_forall fun i => tailans18_sub _ (b i) (f i))

end Selection
