import Run18SecantCurvature
import Run18SecantBounds

/-! Local conditions on an interval enlarged on both sides. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

structure Sec18Window (V U R : ℝ → ℝ) (D x y δ : ℝ) : Prop where
  lt : x < y
  shift : 0 < δ
  above : ∀ t ∈ Icc (x-δ) (y+δ), V t ≤ U t
  smooth : ∀ t ∈ Icc (x-δ) (y+δ), HasDerivAt U (R t) t
  bend : ∀ a b c, x-δ ≤ a → a < b → b < c → c ≤ y+δ →
    sec18S V b c - sec18S V a b ≤ D*(c-a)

theorem sec18_window {R G T : ℝ → ℝ} (hx : x < y) (hδ : 0 < δ)
    (hs : Icc (x-δ) (y+δ) ⊆ s) (hA : ConcaveOn ℝ s A)
    (hv : V = fun t => A t - B t) (hD : 0 ≤ D)
    (hb : ∀ t ∈ s, HasDerivAt B (G t) t)
    (hg : ∀ t ∈ s, HasDerivAt G (T t) t)
    (ht : ∀ t ∈ s, -D ≤ T t)
    (he : ∀ t ∈ s, V t ≤ U t) (hr : ∀ t ∈ s, HasDerivAt U (R t) t) :
    Sec18Window V U R D x y δ := by
  refine ⟨hx,hδ,fun t h => he t (hs h),fun t h => hr t (hs h),?_⟩
  intro a b c ha hab hbc hc
  have hac := (hab.trans hbc).le
  exact sec18_curve hab hbc (hs ⟨ha,hac.trans hc⟩) (hs ⟨ha.trans hac,hc⟩) hA hv hD hb hg ht

end Selection
