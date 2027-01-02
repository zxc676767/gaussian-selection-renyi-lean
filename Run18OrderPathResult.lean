import Run18OrderPathCross
import Run18OrderPathEscape

/-! Every fixed positive-entropy law below a prescribed normalized mass reaches it at some strictly smaller order above one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordpath18_result [NeZero n] (hu : 0 < u) (hx : 0 < x)
    (hd : ∀ v ∈ Ioc 0 u, 0 < centerlaw18D v)
    (hp : Law p) (he : entropy (1+u) p = h) (hh : 0 < h) (hl : centerlaw18M u h < x) :
    ∃ v ∈ Ioo 0 u, centerlaw18M v (entropy (1+v) p) = x := by
  obtain ⟨c,hc,ht⟩ := ordpath18_bound hp hu he hh
  have hw : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 u := Ioo_mem_nhdsGT hu
  obtain ⟨y,hy,hm⟩ := (hw.and (ordpath18_escape hp hc ht hx)).exists
  rw [← ordpath18_eq hp hu he] at hl
  obtain ⟨v,hv,hv'⟩ := ordpath18_cross hp hy.1 hy.2.le le_rfl hd hl hm
  exact ⟨v,⟨hy.1.trans hv.1,hv.2⟩,hv'⟩

end Selection
