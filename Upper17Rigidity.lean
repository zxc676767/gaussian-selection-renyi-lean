import Upper17Extend

noncomputable section
open Set Real Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} [NeZero n] {α h : ℝ}

theorem upper17_rigidity (B : Orbit11Block n k l (n-(k+l)))
    (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (hr : (k,l) ∈ fill15UpperRows n h)
    (hs : Upper17Smooth B α) (hi : (upper17Wins n α h (k,l)).Infinite) :
    n = 3 ∧ k = 1 ∧ l = 1 ∧ n-(k+l) = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ d, (t,d) ∈ upper17Sol B α h := by
  obtain ⟨_,hl,hu,_⟩ := hi.nonempty
  obtain ⟨R,_,_⟩ := upper17_shape hh hr hu
  have he := upper17_extend B ha hh hr hl hs hi
  have h₀ := he 0 ⟨le_rfl,zero_le_one⟩
  have h₁ := he 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,⟨d,hd⟩,hu'⟩ := ((h₀.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Iio (0:ℝ)))).exists
  obtain ⟨v,⟨e,he'⟩,hv'⟩ := ((h₁.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (1:ℝ)))).exists
  have hk := (upper17_cross B R.left hl R.right ha hd.1
    (upper17_solution B ha hh R.left hd)).1 hu'
  have hm := (upper17_cross B R.left hl R.right ha he'.1
    (upper17_solution B ha hh R.left he')).2 hv'
  simp only [fill15UpperRows,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hr
  change 0 < l at hl
  exact ⟨by omega,hk,by omega,hm,fun t ht => (he t ht).self_of_nhds⟩

/-- The regularity assumptions are per three-level row. -/
def Upper17Rows (n : ℕ) [NeZero n] (α h : ℝ) : Prop :=
  ∀ k l, (k,l) ∈ fill15UpperRows n h → 0 < l →
    ∃ B : Orbit11Block n k l (n-(k+l)), Upper17Smooth B α

theorem upper17_regular_finite (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hn : n ≠ 3) (hs : Upper17Rows n α h) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite := by
  apply (upper17_rows_iff ha hh).mpr
  rintro ⟨k,l⟩ hr
  by_contra hi
  have hi' : (upper17Wins n α h (k,l)).Infinite := hi
  obtain ⟨_,hl,_⟩ := hi'.nonempty
  obtain ⟨B,hB⟩ := hs k l hr hl
  exact hn (upper17_rigidity B ha hh hr hB hi').1

end Selection