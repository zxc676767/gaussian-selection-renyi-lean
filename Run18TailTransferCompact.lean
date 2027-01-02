import Run18TailTransferRecover

/-! On every finer ultrafilter the tail vector converges, and the
limit belongs to the prescribed simplex. -/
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

theorem tailpass18_compact (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (U : Ultrafilter ι) (hu : (U : Filter ι) ≤ F) :
    ∃ v ∈ shiftpair18Set n m,
      Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) (U : Filter ι) (𝓝 v) := by
  let Y i := tailwidth18Y (P i) (J i) (b i)
  let B := Icc (0 : Fin n → ℝ) (fun _ => m+1)
  have he : ∀ᶠ i in F, Y i ∈ B := by
    filter_upwards [hv,star18_window hp hb hm] with i hi hh
    have hl := tailwidth18_box hi.1 (hh _ _ _ hi.1 hi.2.1 hi.2.2)
    exact ⟨fun k => (hl k).1,fun k => (hl k).2⟩
  have hh : B ∈ U.map Y := hu he
  obtain ⟨v,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map Y) hh
  have hy : Tendsto Y (U : Filter ι) (𝓝 v) := ht
  exact ⟨v,tailmass18_location (P:=P) (J:=J) hp (hb.mono_left hu)
    (hm.mono_left hu) (hv.filter_mono hu) hy,hy⟩

end Selection
