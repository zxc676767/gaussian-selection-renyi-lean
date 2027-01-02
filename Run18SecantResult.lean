import Run18SecantSmooth
import Run18SecantWindow

/-! Transfer all shrinking secants, even when their length is much smaller than the comparison error. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

variable {f g j k : ι → ℝ} {P Q R : ι → ℝ → ℝ}

theorem sec18_transfer (hf : Tendsto f F (𝓝 m)) (hg : Tendsto g F (𝓝 m))
    (hj : Tendsto j F (𝓝 0)) (hk : Tendsto (fun i => k i * j i) F (𝓝 0))
    (hw : ∀ᶠ i in F, Sec18Window (P i) (Q i) (R i) (k i) (f i) (g i) (j i))
    (ht : ∀ v : ι → ℝ, Tendsto v F (𝓝 m) → Tendsto (fun i => R i (v i)) F (𝓝 L))
    (he : ∀ v : ι → ℝ, Tendsto v F (𝓝 m) →
      Tendsto (fun i => (Q i (v i) - P i (v i)) / j i) F (𝓝 0)) :
    Tendsto (fun i => sec18S (P i) (f i) (g i)) F (𝓝 L) := by
  have hl : Tendsto (fun i => f i-j i) F (𝓝 m) := by simpa only [sub_zero] using hf.sub hj
  have hr : Tendsto (fun i => g i+j i) F (𝓝 m) := by simpa only [add_zero] using hg.add hj
  have hu := sec18_smooth (Q:=Q) hf hr
    (hw.mono fun _ h => h.lt.trans (lt_add_of_pos_right _ h.shift))
    (hw.mono fun _ h t ht => h.smooth t
      ⟨(sub_le_self _ h.shift.le).trans ht.1,ht.2⟩) ht
  have hv := sec18_smooth (Q:=Q) hl hg
    (hw.mono fun _ h => (sub_lt_self _ h.shift).trans h.lt)
    (hw.mono fun _ h t ht => h.smooth t
      ⟨ht.1,ht.2.trans (le_add_of_nonneg_right h.shift.le)⟩) ht
  have hlow := (hu.sub (he _ hr)).sub hk
  have hhigh := (hv.add (he _ hl)).add hk
  rw [sub_zero,sub_zero] at hlow
  rw [add_zero,add_zero] at hhigh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hw.mono fun _ h => (sec18_bounds h.lt h.shift h.bend h.above).1)
    (hw.mono fun _ h => (sec18_bounds h.lt h.shift h.bend h.above).2)

end Selection
