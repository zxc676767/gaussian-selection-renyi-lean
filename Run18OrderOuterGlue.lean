import Run18OrderOuterRows
import Run18OrderLevelResult

/-! Extend the compact profile to either exterior region using only the order of the transition entropies and the two extreme classes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordouter18_glue [NeZero n] {H : Fin (n-1) → ℝ}
    (hu : 0 < u) (hd : 0 < centerlaw18D u)
    (hw : ∀ i : Fin (n-1), tailtie18Witness n (i.val+1) ε u (H i))
    (ho : ordlevel18Ends n u h)
    (hp : centerlaw18M u h ∈ trstair18Box (n-1) → trstair18Profile n u h H) :
    trstair18Profile n u h H := by
  have hb (i : Fin (n-1)) : centerlaw18M u (H i) ∈ trstair18Box (n-1) :=
    trstair18_box i.isLt (hw i).2.1
  have hm := centerlaw18_mono hu hd
  rcases lt_or_ge (centerlaw18M u h) (tailtie18Mid 0) with hs|hs
  · have hl (i : Fin (n-1)) : h < H i :=
      hm.lt_iff_lt.mp (hs.trans_le (hb i).1)
    exact ordouter18_profile hu (ordouter18_lower hl) Nat.one_pos (NeZero.pos n) (ho.1 hs.le)
  rcases le_or_gt (centerlaw18M u h) (tailtie18Mid (n-1)) with ht|ht
  · exact hp ⟨hs,ht⟩
  have hr (i : Fin (n-1)) : H i < h :=
    hm.lt_iff_lt.mp ((hb i).2.trans_lt ht)
  exact ordouter18_profile hu (ordouter18_upper hr) (NeZero.pos n) le_rfl (ho.2 ht.le)

end Selection
