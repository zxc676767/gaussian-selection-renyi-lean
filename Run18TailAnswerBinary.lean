import Run18TailAnswerLimit

/-! In ambient dimension two the tail simplex has only one
coordinate. The same formula works for both extrema. -/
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

theorem tailans18_singleton (hp : 0 < m) (upper : Bool) :
    tailpass18Win upper m (fun _ : Fin 1 => m) := by
  have he : ∀ p ∈ shiftpair18Set 1 m, p = fun _ => m := by
    intro p hv
    have hh := hv.2
    rw [Fin.sum_univ_one] at hh
    funext i
    rw [Subsingleton.elim i 0]
    exact hh
  refine ⟨⟨fun _ => hp.le,by rw [Fin.sum_univ_one]⟩,?_⟩
  cases upper
  · apply isMinOn_iff.mpr
    intro p hv
    rw [he p hv]
  apply isMaxOn_iff.mpr
  intro p hv
  rw [he p hv]

theorem tailans18_binary (upper : Bool) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => tailans18Z upper 1 (b i) (f i)) F
      (𝓝 (tailtay18C * shiftpair18F m)) := by
  simpa only [shiftpair18Cost,Fin.sum_univ_one] using
    tailans18_limit hp hb hm (tailans18_singleton hp upper)

end Selection
