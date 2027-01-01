import Upper17Branch

noncomputable section
open Set Filter
open scoped Topology
namespace Selection

variable {K : Set Upper17Plane} {P W : Upper17Plane → ℝ} {a b u : ℝ}

theorem upper17_acc_graph {g : ℝ → Upper17Plane}
    (hback : ∀ z ∈ upper17Curve P W a b, z.1 ∈ Ioo (0:ℝ) 1 → z ∈ K)
    (hu : u ∈ Ioo (0:ℝ) 1)
    (hg : ∀ᶠ t in 𝓝 u, ContinuousAt g t ∧ (g t).1 = t ∧ g t ∈ upper17Curve P W a b) :
    g u ∈ derivedSet K := by
  rw [mem_derivedSet,accPt_iff_frequently]
  intro hn
  have hc := hg.self_of_nhds
  have hy := hc.1.eventually hn
  have hm : ∀ᶠ t in 𝓝 u, t ∈ Ioo (0:ℝ) 1 := isOpen_Ioo.mem_nhds hu
  have ht := ((hg.and hm).and hy).filter_mono (nhdsWithin_le_nhds (s := {u}ᶜ))
  obtain ⟨v,⟨⟨hv,hv'⟩,hn'⟩,hne⟩ := (ht.and eventually_mem_nhdsWithin).exists
  have hne' : g v ≠ g u := fun e => hne
    (hv.2.1.symm.trans ((congrArg Prod.fst e).trans hc.2.1))
  exact hn' ⟨hne',hback (g v) hv.2.2 (by rwa [hv.2.1])⟩

/-- A compact regular window with infinitely many points must have a
whole analytic arc of solutions above every angular coordinate. -/
theorem upper17_project (hK : IsCompact K) (hfront : K ⊆ upper17Window P W a b)
    (hback : ∀ z ∈ upper17Curve P W a b, z.1 ∈ Ioo (0:ℝ) 1 → z ∈ K)
    (hr : ∀ z ∈ upper17Window P W a b, Upper17Regular P W z)
    (hi : K.Infinite) :
    Icc (0:ℝ) 1 ⊆ Prod.fst '' derivedSet K := by
  let S := K
  let T := Prod.fst '' derivedSet S
  have hsub : derivedSet S ⊆ S := (isClosed_iff_derivedSet_subset _).mp hK.isClosed
  have hc : IsClosed T :=
    ((hK.of_isClosed_subset (isClosed_derivedSet S) hsub).image continuous_fst).isClosed
  have hl {x : ℝ} (hx : x ∈ T) : ∀ᶠ u in 𝓝 x, u ∈ Ioo (0:ℝ) 1 → u ∈ T := by
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨g,hg⟩ := upper17_branch (hr z (hfront (hsub hz))) (hfront (hsub hz))
      (derivedSet_mono _ _ hfront hz)
    filter_upwards [hg,hg.eventually_nhds] with u hu h' hI
    exact ⟨g u,upper17_acc_graph hback hI h',hu.2.1⟩
  have he : Ioo (0:ℝ) 1 ⊆ interior T ∪ Tᶜ := by
    intro x hx
    by_cases h : x ∈ T
    · left
      exact mem_interior_iff_mem_nhds.mpr
        (((show ∀ᶠ u in 𝓝 x, u ∈ Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hx).mp (hl h)) : ∀ᶠ u in 𝓝 x, u ∈ T)
    exact Or.inr h
  obtain ⟨z,hz,hz'⟩ := hi.exists_accPt_of_subset_isCompact hK Subset.rfl
  have ht : z.1 ∈ T := ⟨z,hz',rfl⟩
  have hb : z.1 ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact (hfront hz).1
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hb _ (hl ht)
  have hyT : y ∈ T := hy hy'
  have hu : (Ioo (0:ℝ) 1 ∩ interior T).Nonempty :=
    ⟨y,hy',(he hy').resolve_right (fun h => h hyT)⟩
  have ha : Ioo (0:ℝ) 1 ⊆ interior T :=
    isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior hc.isOpen_compl
      (Set.disjoint_left.mpr fun _ hx h => h (interior_subset hx)) he hu
  rw [←closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  exact closure_minimal (ha.trans interior_subset) hc

end Selection