import Upper16Limit

noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace Selection

theorem upper16_finite (n : ℕ) (α h : ℝ) (d : ℕ) :
    (upper16All n α h d).Finite := by
  let f : (Fin n → ℝ) × Equiv.Perm (Fin n) → (Fin n → ℝ) := fun z => z.1 ∘ z.2
  have ht := ((upper16Net n α h d).finite_toSet.prod
    (Set.finite_univ (α := Equiv.Perm (Fin n)))).image f
  apply ht.subset
  rintro p ⟨q,hq,σ,rfl⟩
  exact ⟨(q,σ),⟨hq,Set.mem_univ _⟩,rfl⟩

variable {n : ℕ} [NeZero n] {α h : ℝ}

/-- Uniform coverage of all maximizers, with the mesh threshold allowed
to depend on the requested precision. The reverse inclusion is exact. -/
theorem upper16_uniform (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ p : Fin n → ℝ, Orbit11Opt true α h p →
      ∃ q ∈ upper16All n α h d, dist p q < ε := by
  obtain ⟨s,hs,hf,hc⟩ := finite_cover_balls_of_compact
    (upper16_compact ha h (n := n)) (half_pos he)
  have ht : ∀ᶠ d : ℕ in atTop, ∀ x ∈ s, ∃ q ∈ upper16All n α h d, dist x q < ε/2 :=
    (eventually_all_finite hf).mpr fun _ hx => upper16_approx ha hh (hs hx) (half_pos he)
  filter_upwards [ht] with d hd p hp
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hc hp)
  obtain ⟨hxs,hb⟩ := mem_iUnion.mp hx
  obtain ⟨q,hq,hq'⟩ := hd x hxs
  refine ⟨q,hq,(dist_triangle p x q).trans_lt ?_⟩
  exact (add_lt_add (mem_ball.mp hb) hq').trans_eq (add_halves ε)

theorem upper16_isolated (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    {p : Fin n → ℝ} (hp : Orbit11Opt true α h p)
    (hc : IsClosed ({q : Fin n → ℝ | Orbit11Opt true α h q} \ {p})) :
    ∀ᶠ d : ℕ in atTop, p ∈ upper16All n α h d := by
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl p (by simp)
  filter_upwards [upper16_approx ha hh hp he] with d hd
  obtain ⟨q,hq,hdq⟩ := hd
  have heq : q = p := by
    by_contra h
    exact hb (mem_ball.mpr (by rwa [dist_comm])) ⟨upper16_exact ha hh hq,h⟩
  rwa [←heq]

/-- Eventual equality, even in the presence of finitely many ties. This
does not assert that the optimizer set is always finite. -/
theorem upper16_stabilizes (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite ↔
      ∀ᶠ d : ℕ in atTop, upper16All n α h d = {p | Orbit11Opt true α h p} := by
  constructor
  · intro hf
    have ht : ∀ᶠ d : ℕ in atTop, ∀ p ∈ {p : Fin n → ℝ | Orbit11Opt true α h p},
        p ∈ upper16All n α h d := (eventually_all_finite hf).mpr fun _ hp =>
      upper16_isolated ha hh hp (hf.diff.isClosed)
    filter_upwards [ht] with d hd
    exact Set.Subset.antisymm (fun _ hp => upper16_exact ha hh hp) (fun p hp => hd p hp)
  intro ht
  obtain ⟨d,hd⟩ := ht.exists
  rw [←hd]
  exact upper16_finite n α h d

end Selection