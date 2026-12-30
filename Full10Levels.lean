import Full10Stationary
import Full10Multiplicity

/-! The number of positive levels and the multiplicities on a fixed
face. All conclusions are stated directly for the width. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α β h : ℝ}

theorem full10_once {i : Fin n} (hu : ¬ MassRepeated p (p i)) : ∃! j, p j = p i :=
  ⟨i,rfl,fun j hj => Classical.byContradiction fun hne => hu ⟨j,i,hne,hj,rfl⟩⟩

variable [NeZero n]

structure Full10Levels (α h : ℝ) (p : Fin n → ℝ) : Prop where
  priced : ∀ v, PriceSolution α h p v → (positiveMasses p).card ≤ 3
  stationary : Full10Stationary α h p → (positiveMasses p).card ≤ 3
  maximum : IsLocalMaxOn gaussianWidth (full10Face α h p) p →
    (positiveMasses p).card ≤ 3 ∧
    ∀ i j k, 0 < p i → p i < p j → p j < p k → ∃! l, p l = p j
  minimum : IsLocalMinOn gaussianWidth (full10Face α h p) p →
    (positiveMasses p).card ≤ 3 ∧
    (∀ i j, 0 < p i → p i < p j → (∃! l, p l = p i) ∨ (∃! l, p l = p j)) ∧
    (∀ i j k, 0 < p i → p i < p j → p j < p k → (∃! l, p l = p i) ∧ (∃! l, p l = p k))

theorem full10_levels (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hw : ∀ v, PriceSolution α h p v → Full10Window α p v) : Full10Levels α h p := by
  have ht (v) (hs : PriceSolution α h p v) := hs.full10_three ha (hw v hs)
  refine ⟨ht,?_,?_,?_⟩
  · intro hs
    obtain ⟨v,hv⟩ := full10_face_solution ha hp he hs
    exact ht v hv
  · intro hm
    obtain ⟨v,hs⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inr hm))
    obtain ⟨hc,hn⟩ := hs.full10_max_shape ha (hw v hs) hm
    exact ⟨hc,fun i j k hi hij hjk => full10_once (hn i j k hi hij hjk)⟩
  intro hm
  obtain ⟨v,hs⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inl hm))
  obtain ⟨hc,hn,ht⟩ := hs.full10_min_shape ha (hw v hs) hm
  refine ⟨hc,?_,?_⟩
  · intro i j hi hij
    by_cases h1 : MassRepeated p (p i)
    · exact Or.inr (full10_once fun h2 => hn i j hi hij ⟨h1,h2⟩)
    exact Or.inl (full10_once h1)
  intro i j k hi hij hjk
  obtain ⟨h1,h2⟩ := ht i j k hi hij hjk
  exact ⟨full10_once h1,full10_once h2⟩

theorem full10_levels_small (ha : 1 < α) (hb : α-1 ≤ 1/37)
    (hp : Law p) (he : entropy α p = h) : Full10Levels α h p :=
  full10_levels ha hp he (fun _ hs => hs.full10_small ha hb)

theorem full10_levels_all (ht : Slide10Test) (ha : 1 < α)
    (hp : Law p) (he : entropy α p = h) : Full10Levels α h p :=
  full10_levels ha hp he (fun _ hs => hs.full10_window ht)

theorem full10_levels_beta (ht : Slide10Test) (hb : 0 < β)
    (hp : Law p) (he : entropy (1+β) p = h) : Full10Levels (1+β) h p :=
  full10_levels_all ht (by linarith only [hb]) hp he

end Selection
