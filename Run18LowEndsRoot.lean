import TwoLevelFinite

/-! The two positive masses on a two-point support are fixed by the
entropy and the order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q : Fin n → ℝ} {a h x y : ℝ}

theorem lowends18_root (ha : 1 < a) (hp : Law p) (he : entropy a p = h)
    (ht : TwoMass p 1 1 x y) (hq : Law q) (hf : entropy a q = h) (hu : TwoPattern q 1 1) :
    TwoMass q 1 1 x y := by
  obtain ⟨z,hz,hx,hy⟩ := ht.root (by decide) (by decide) ha hp he
  obtain ⟨b,c,hbc⟩ := hu
  obtain ⟨hb,hc⟩ := hz.identify (by decide) (by decide) ha hbc hq hf
  rw [hx,hy,← hb,← hc]
  exact hbc

end Selection
