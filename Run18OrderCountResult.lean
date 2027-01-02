import Run18OrderCountUnique

/-! The whole entropy staircase, including the number and uniqueness of all adjacent support changes, comparisons between arbitrary solutions and labeled optimizer sets. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordcount18_result (n : ℕ) [NeZero n] (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∃ H : Fin (n-1) → ℝ, ordouter18Law n ε u H ∧
      ordcount18Events n u = range H ∧ (ordcount18Events n u).ncard = n-1 ∧
      (∀ i, trsupp18Sizes n u (H i) = {i.val+2,i.val+3}) ∧
      (∀ i : Fin (n-1), ∃! h, h ∈ Ioo 0 (log ↑(n+1 : ℕ)) ∧
        i.val+2 ∈ trsupp18Sizes n u h ∧ i.val+3 ∈ trsupp18Sizes n u h) ∧
      (∀ h ∈ Ioo 0 (log ↑(n+1 : ℕ)), trsupp18Sizes n u h =
        {2+(Finset.univ.filter (fun i => H i < h)).card,
         2+(Finset.univ.filter (fun i => H i ≤ h)).card}) ∧
      ∀ x y, 0 < x → x < y → y < log ↑(n+1 : ℕ) →
        ∀ p q : Fin (n+1) → ℝ, Orbit11Opt false (1+u) x p → Orbit11Opt false (1+u) y q →
          (positiveSupport p).card ≤ (positiveSupport q).card := by
  obtain ⟨δ,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ordouter18_result n he)
  refine ⟨δ,hd,?_⟩
  intro u hu
  obtain ⟨H,ht⟩ := hb hu
  have hi := ordcount18_inside ht
  have hs := ordcount18_set ht.1 hi ht.2.2
  refine ⟨H,ht,hs,ordcount18_count ht.1 hs,fun i => ordcount18_rank ht.1 i (ht.2.2 _ (hi i)),
    ordcount18_unique ht,fun _ hh => trsupp18_explicit (ht.2.2 _ hh),?_⟩
  intro x y hx hxy hy p q
  exact trsupp18_order hxy (ht.2.2 x ⟨hx,hxy.trans hy⟩) (ht.2.2 y ⟨hx.trans hxy,hy⟩)

end Selection
