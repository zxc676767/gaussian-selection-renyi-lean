import Upper17Project
import Upper17Model

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h : ℝ}

/-- Local regularity obligations, stated separately from the maximization
problem. The derivative is required only at positive radii. -/
structure Upper17Smooth (B : Orbit11Block n k l m) (α : ℝ) : Prop where
  power : Continuous (upper17P k l m α)
  width : Continuous (upper17W B)
  regular : ∀ z : Upper17Plane, z.1 ∈ Icc (0:ℝ) 1 → 0 < z.2 →
    Upper17Regular (upper17P k l m α) (upper17W B) z

omit [NeZero n] in
theorem upper17_zero (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : (k,l) ∈ fill15UpperRows n h) (t : ℝ) :
    upper17P k l (n-(k+l)) α (t,0) < exp ((1-α)*h) := by
  obtain ⟨R,_,hi⟩ := upper17_shape hh hr (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  have h₀ : orbit11Power k l (n-(k+l)) α t 0 = orbit11Power k l (n-(k+l)) α (1/2) 0 := by
    simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,orbit11D]
  rw [upper17P,h₀,R.power_zero]
  exact profileTargetStrict ha hi

theorem upper17_front (B : Orbit11Block n k l (n-(k+l)))
    (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (hr : (k,l) ∈ fill15UpperRows n h)
    (hs : Upper17Smooth B α) :
    closure (upper17Core B α h) ⊆ upper17Window (upper17P k l (n-(k+l)) α)
      (upper17W B) (exp ((1-α)*h)) (fill15Upper n α h) := by
  have hc : IsClosed {z : Upper17Plane | z.1 ∈ Icc (0:ℝ) 1 ∧ 0 ≤ z.2 ∧
      upper17P k l (n-(k+l)) α z = exp ((1-α)*h) ∧ upper17W B z = fill15Upper n α h} :=
    (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_eq hs.power continuous_const).inter (isClosed_eq hs.width continuous_const)))
  rintro ⟨t,d⟩ hz
  have hsub : upper17Core B α h ⊆ {z : Upper17Plane | z.1 ∈ Icc (0:ℝ) 1 ∧ 0 ≤ z.2 ∧
      upper17P k l (n-(k+l)) α z = exp ((1-α)*h) ∧ upper17W B z = fill15Upper n α h} :=
    fun _ h' => ⟨⟨h'.1.1.le,h'.1.2.le⟩,h'.2.1.le,h'.2.2⟩
  obtain ⟨ht,hd,hp,hw⟩ := closure_minimal hsub hc hz
  refine ⟨ht,hd.lt_of_ne ?_,hp,hw⟩
  intro e
  change 0 = d at e
  subst d
  exact (upper17_zero ha hh hr t).ne hp

/-- An infinite winning row forces continuation to both sides of the
closed angle interval, even though the parametrization was originally
used only on its interior. -/
theorem upper17_extend (B : Orbit11Block n k l (n-(k+l)))
    (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (hr : (k,l) ∈ fill15UpperRows n h)
    (hl : 0 < l) (hs : Upper17Smooth B α) (hi : (upper17Wins n α h (k,l)).Infinite) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 t, ∃ d, (u,d) ∈ upper17Sol B α h := by
  have hK := upper17_compact B ha hh hr hl
  have hf := upper17_front B ha hh hr hs
  have hinf : (closure (upper17Core B α h)).Infinite := by
    intro hc
    apply hi
    refine (hc.image Prod.fst).subset ?_
    intro u hu
    exact ⟨(u,orbit11Radius k l (n-(k+l)) α h u),subset_closure ((upper17_interior B ha hh hr hl _).mpr ⟨hu,rfl⟩),rfl⟩
  have he := upper17_project hK hf (fun _ hS hI => subset_closure ⟨hI,hS⟩)
    (fun z hz => hs.regular z hz.1 hz.2.1) hinf
  intro t ht
  obtain ⟨z,hz,rfl⟩ := he ht
  have hz' := hf ((isClosed_iff_derivedSet_subset _).mp hK.isClosed hz)
  obtain ⟨g,hg⟩ := upper17_branch (hs.regular z hz'.1 hz'.2.1) hz'
    (derivedSet_mono _ _ hf hz)
  filter_upwards [hg] with u hu
  refine ⟨(g u).2,?_⟩
  have hgu : (u,(g u).2) = g u := Prod.ext hu.2.1.symm rfl
  rw [hgu]
  exact hu.2.2

end Selection