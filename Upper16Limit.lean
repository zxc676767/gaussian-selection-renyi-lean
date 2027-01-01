import Upper16Net

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

theorem upper16_approx (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hp : Orbit11Opt true α h p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ q ∈ upper16All n α h d, dist p q < ε := by
  obtain ⟨k,l,hr,H,u,hu,hw,σ,rfl⟩ := (fill15_upper ha hh).mp hp
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  have hc := (upper16_point S ha σ) u hu
  obtain ⟨δ,hd,hc'⟩ := Metric.continuousWithinAt_iff.mp hc ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (2/δ)
  filter_upwards [eventually_ge_atTop N] with d hd'
  have hD : 2/δ < (d:ℝ) := hN.trans_le (by exact_mod_cast hd')
  have hpos : (0:ℝ) < d := (by positivity : (0:ℝ) < 2/δ).trans hD
  have hsmall : 2/(d:ℝ) < δ := (div_lt_iff₀ hpos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hD)
  obtain ⟨j,hj,hj'⟩ := upper16_complete ha hh hr hu hw (Nat.cast_pos.mp hpos)
  have hv := (upper16_sound ha hh hj).2.1
  let v := upper16Pick n k l α h d j
  have hq : orbit11Point α h v H ∈ upper16Net n α h d :=
    Finset.mem_image.mpr ⟨((k,l),j),hj,upper16_center_eq H⟩
  refine ⟨_,⟨_,hq,σ,rfl⟩,?_⟩
  rw [dist_comm]
  exact hc' hv (hj'.trans hsmall)

/-- Closure after deleting any finite prefix recovers exactly all maxima,
with no uniqueness or isolation hypothesis on the winning angles. -/
theorem upper16_classify (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (N : ℕ) :
    {p : Fin n → ℝ | Orbit11Opt true α h p} =
      closure (⋃ d ≥ N, upper16All n α h d) := by
  apply Set.Subset.antisymm
  · intro p hp
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨d,hd,q,hq,hq'⟩ := ((eventually_ge_atTop N).and (upper16_approx ha hh hp he)).exists
    exact ⟨q,mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd,hq⟩⟩,hq'⟩
  apply closure_minimal _ (upper16_compact ha h).isClosed
  intro q hq
  obtain ⟨d,hd⟩ := mem_iUnion.mp hq
  obtain ⟨_,hq'⟩ := mem_iUnion.mp hd
  exact upper16_exact ha hh hq'

end Selection