import Run18TraceTransferMass
import Run18TraceLawResult
import Run18TraceScaleShift
import Run18TailCorrectOverlap

/-! The discrepancy between the binary approximation and the centered width is negligible on the auxiliary length scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trtrans18_gap (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => (tailcurve18U n (b i) (g i) - tailcurve18V n (b i) (g i)) /
      trscale18J (b i)) F (𝓝 0) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hl : Tendsto (fun i => b i * log ((n+1:ℕ):ℝ)) F (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp hb).1.mul_const (log ((n+1:ℕ):ℝ))
  have he := tailcurve18_path n hp hb hg
  have ht := tailcorr18_overlap (N:=fun _ => n+1)
    (Q:=fun i => tailcurve18P n (b i) (g i)) (L:=fun _ => 0)
    (mul_pos hn hp) hb (trtrans18_mass n hp hb hg) hl
    (div_pos centerlaw18_z (by norm_num)) 3
    (he.mono fun _ h => ⟨tailcurve18_law h,rfl,tailcurve18_leader h⟩)
  have hu := ht.div_const (n:ℝ)
  rw [zero_div] at hu
  apply hu.congr'
  filter_upwards [he] with i hi
  rw [((tailcurve18_result n (b i)).2 _ hi).2.2.2,trscale18J,div_inv_eq_mul,tailcurve18K]
  ring

end Selection
