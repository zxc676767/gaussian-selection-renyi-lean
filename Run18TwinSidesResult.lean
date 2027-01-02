import Run18TwinSidesWindow
import Run18TwinCellsResult

/-! Both adjacent minimizing support sets are singletons at every interior entropy, including exceptional levels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}
variable [NeZero n]

def twinsides18At (right : Bool) (h t : ℝ) := if right then h+t else h-t

def twinsides18Set (right : Bool) (n : ℕ) (α h : ℝ) :=
  {i | ∃ d > 0, ∀ t ∈ Ioo (0:ℝ) d, i ∈ Orbit11Supports false n α (twinsides18At right h t)}

theorem twinsides18_unique (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ n ∧ ∃ d ∈ Ioc (0:ℝ) (twinsides18R n h),
      ∀ t ∈ Ioo (0:ℝ) d, Orbit11Supports false n α (twinsides18At right h t) = {i} := by
  obtain ⟨d,hd,hl,hr⟩ := twinsides18_window ha hh
  have hp := hd.1
  let s := if right then Ioo h (h+d) else Ioo (h-d) h
  have hc : IsPreconnected s := by unfold s; split <;> exact isPreconnected_Ioo
  have hs : s ⊆ Ioo 0 (log n) \ twincells18E n α := by unfold s; split <;> assumption
  have ht (t : ℝ) (he : t ∈ Ioo (0:ℝ) d) : twinsides18At right h t ∈ s := by
    obtain ⟨ht₁,ht₂⟩ := he
    cases right <;> simp only [twinsides18At,s,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] <;>
      constructor <;> linarith
  have hm := ht (d/2) ⟨by linarith,by linarith⟩
  have hy := (hs hm).1
  have hb := twinties18_bounds ha hy.1 (twincells18_mem ha (Ioo_subset_Icc_self hy))
  exact ⟨_,hb.1,hb.2.1,d,hd,fun t h' => twincells18_result ha hc hs hm _ (ht t h')⟩

theorem twinsides18_result (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ n ∧ twinsides18Set right n α h = {i} := by
  obtain ⟨i,hl,hu,d,hd,he⟩ := twinsides18_unique ha hh right
  refine ⟨i,hl,hu,?_⟩
  ext j
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨r,hr,hy⟩
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr hd.1)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
    have hz := hy t ⟨ht,h₁⟩
    rwa [he t ⟨ht,h₂⟩,mem_singleton_iff] at hz
  rintro rfl
  exact ⟨d,hd.1,fun t ht => by rw [he t ht]; exact mem_singleton _⟩

end Selection
