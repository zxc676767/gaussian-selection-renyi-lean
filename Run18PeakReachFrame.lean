import Run18PeakMoveLaw
import Run18TailMassLimit

/-! Determine the leading pair's total mass and the mass of the frozen labels directly from the original entropy fiber. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}
variable {w d : ℝ} {W X Y : ι → ℝ}

structure PeakReach18Data (P : ι → Fin (n+1) → ℝ) (I J : ι → Fin (n+1)) (b f : ι → ℝ)
    (F : Filter ι) (m t : ℝ) : Prop where
  mass : 0 < m
  pos : 0 < t
  ord : Tendsto b F (𝓝[>] 0)
  norm : Tendsto (fun k => centerlaw18M (b k) (f k)) F (𝓝 m)
  second : Tendsto (fun k => P k (J k) / centerlaw18R (b k)) F (𝓝 t)
  valid : ∀ᶠ k in F, Law (P k) ∧ entropy (1+b k) (P k) = f k ∧
    (∀ l, P k l ≤ P k (I k)) ∧ J k ≠ I k

def peakreach18W (P : ι → Fin (n+1) → ℝ) (I J : ι → Fin (n+1)) (k : ι) :=
  P k (I k) + P k (J k)

theorem PeakReach18Data.frozen (H : PeakReach18Data P I J b f F m t) :
    Tendsto (fun k => (1-peakreach18W P I J k)/centerlaw18R (b k)) F (𝓝 (m-t)) := by
  have h1 := tailmass18_limit (P:=P) (J:=I) H.mass H.ord H.norm
    (H.valid.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  apply (h1.sub H.second).congr'
  filter_upwards with k
  rw [peakreach18W,← sub_div,sub_sub]

theorem PeakReach18Data.total (H : PeakReach18Data P I J b f F m t) :
    Tendsto (peakreach18W P I J) F (𝓝 1) := by
  have h := (H.frozen.mul (centerlaw18_zero H.ord)).const_sub 1
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with k
  rw [div_mul_cancel₀ _ (centerlaw18_radius _).ne',sub_sub_cancel]

theorem PeakReach18Data.cap (H : PeakReach18Data P I J b f F m t) :
    ∀ᶠ k in F, peakreach18W P I J k ≤ 1 := by
  filter_upwards [H.valid] with k h
  rw [peakreach18W,← h.1.2,← Finset.add_sum_erase _ _ (Finset.mem_univ (I k))]
  exact add_le_add le_rfl (Finset.single_le_sum (f:=P k) (fun i _ => h.1.1 i)
    (Finset.mem_erase.mpr ⟨h.2.2.2,Finset.mem_univ _⟩))

end Selection
