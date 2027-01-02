import Run18ThreeLevelStrict
import Run18ThreeLevelInterpolate

/-! At most one sorted ternary maximizer for every order above one, including all ties and support boundaries. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_unique (ha : 1 < α) (hp : ThreeLevel18 α h p)
    (hq : ThreeLevel18 α h q) (hp' : Orbit11Opt true α h p)
    (hq' : Orbit11Opt true α h q) : p = q := by
  have no (s t : Fin 3 → ℝ) (hs : ThreeLevel18 α h s) (ht : ThreeLevel18 α h t)
      (hs' : Orbit11Opt true α h s) (ht' : Orbit11Opt true α h t) (h₀ : s 0 < t 0) : False := by
    obtain ⟨x,hx,hx'⟩ := exists_between h₀
    obtain ⟨r,hr,he,_⟩ := threelevel18_interpolate ha hs ht ⟨hx,hx'⟩
    have hgap := threelevel18_strict ha hs ht hr (hx.trans_eq he.symm) (he.trans_lt hx')
    have le (y : Fin 3 → ℝ) (hy : Orbit11Opt true α h y) :
        gaussianWidth r ≤ gaussianWidth y :=
      isMaxOn_iff.mp (show IsMaxOn gaussianWidth {v | Law v ∧ entropy α v = h} y
        from hy.2.2) r ⟨hr.1,hr.2.1⟩
    exact (not_lt_of_ge (le_min (le s hs') (le t ht'))) hgap
  apply hp.inject hq ha
  exact le_antisymm (le_of_not_gt (no q p hq hp hq' hp')) (le_of_not_gt (no p q hp hq hp' hq'))

end Selection
