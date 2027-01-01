import Orbit12Sides
import Orbit12Moment

/-! The support threshold at any fixed width, including equality.
Here the threshold is in the Rényi order itself, i.e. one plus
the order increment. A zero increment is allowed in this definition. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] {a b α γ w : ℝ}

theorem orbit12_width_bound (hk : 0 < k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) : w ∈ Icc 0 (orbit12Top n) := by
  obtain ⟨hp,_,he,_⟩ := orbit12_uniform (by norm_num : (1:ℝ) < 2) hk hn
  exact ⟨hw.1,hw.2.trans (he.ge.trans (orbit12_top hp).2)⟩

theorem orbit12_side_ex (hk : 0 < k) (hn : k ≤ n) (ha : 1 < α)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    Orbit12Side true n k α w ∨ Orbit12Side false n k α w := by
  obtain ⟨p,hp⟩ := orbit12_attained false ha (orbit12_width_bound hk hn hw)
  rcases lt_or_ge k (positiveSupport p).card with h|h
  · exact Or.inl ⟨p,hp,h⟩
  exact Or.inr ⟨p,hp,h⟩

theorem orbit12_side_sep (ha : 1 < α)
    (hl : Orbit12Side false n k α w) (hr : Orbit12Side true n k γ w) : γ ≤ α := by
  obtain ⟨p,hp,hs⟩ := hl
  obtain ⟨q,hq,ht⟩ := hr
  change (positiveSupport p).card ≤ k at hs
  change k < (positiveSupport q).card at ht
  exact le_of_not_gt fun h => ht.not_le ((orbit12_support_order ha h hp hq).trans hs)

theorem orbit12_side_fiber (big : Bool) (ha : 1 < a) (b : ℝ)
    (hk : 0 < k) (hn : k ≤ n) (hw : w ≤ orbit11UniformWidth k) :
    IsClosed {t ∈ Icc a b | Orbit12Side big n k t w} := by
  have h := (orbit12_side_graph big ha b hk hn).isClosed.preimage
    (show Continuous (fun t : ℝ => (t,w)) by fun_prop)
  simpa [Set.preimage,hw] using h

def orbit12Orders (n k : ℕ) [NeZero n] (w : ℝ) :=
  insert (1:ℝ) {a : ℝ | 1 < a ∧ Orbit12Side true n k a w}

def orbit12Cut (n k : ℕ) [NeZero n] (w : ℝ) := sSup (orbit12Orders n k w)

theorem orbit12_orders_cap (hk : 0 < k) (hn : k ≤ n)
    (hw : w ≤ orbit11UniformWidth k) :
    (24:ℝ)/17 ∈ upperBounds (orbit12Orders n k w) := by
  rintro γ (rfl|⟨_,p,hp,hs⟩)
  · norm_num
  change k < (positiveSupport p).card at hs
  exact le_of_not_gt fun h => hs.not_le (orbit12_strong_cap hk hn h.le hw hp)

theorem orbit12_cut_bounds (hk : 0 < k) (hn : k ≤ n)
    (hw : w ≤ orbit11UniformWidth k) : orbit12Cut n k w ∈ Icc 1 (24/17) := by
  have ht := orbit12_orders_cap hk hn hw
  have h1 : (1:ℝ) ∈ orbit12Orders n k w := Or.inl rfl
  exact ⟨le_csSup ⟨_,ht⟩ h1,csSup_le ⟨1,h1⟩ (fun _ h => ht h)⟩

theorem orbit12_cut_big (hk : 0 < k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) (ha : 1 < α) :
    Orbit12Side true n k α w ↔ α ≤ orbit12Cut n k w := by
  constructor
  · intro h
    exact le_csSup ⟨_,orbit12_orders_cap hk hn hw.2⟩ (Or.inr ⟨ha,h⟩)
  intro h
  obtain ⟨u,hu,hu'⟩ := exists_between ha
  have hsub : Ioo u α ⊆ {t ∈ Icc u α | Orbit12Side true n k t w} := by
    intro t ht
    have ht' := hu.trans ht.1
    refine ⟨Ioo_subset_Icc_self ht,?_⟩
    obtain ⟨s,hs,hs'⟩ := exists_lt_of_lt_csSup
      (show (orbit12Orders n k w).Nonempty from ⟨1,Or.inl rfl⟩) (ht.2.trans_le h)
    have hb : Orbit12Side true n k s w := (Or.resolve_left hs (ht'.trans hs').ne').2
    exact (orbit12_side_ex hk hn ht' hw).resolve_right fun hl =>
      hs'.not_le (orbit12_side_sep ht' hl hb)
  have hinc := closure_minimal hsub (orbit12_side_fiber true hu α hk hn hw.2)
  rw [closure_Ioo hu'.ne] at hinc
  exact (hinc (show α ∈ Icc u α from ⟨hu'.le,le_rfl⟩)).2

theorem orbit12_cut_small (hk : 0 < k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) (ha : 1 < α) :
    Orbit12Side false n k α w ↔ orbit12Cut n k w ≤ α := by
  constructor
  · intro h
    apply csSup_le (show (orbit12Orders n k w).Nonempty from ⟨1,Or.inl rfl⟩)
    rintro t (rfl|⟨_,ht⟩)
    · exact ha.le
    exact orbit12_side_sep ha h ht
  intro h
  have hsub : Ioo α (α+1) ⊆ {t ∈ Icc α (α+1) | Orbit12Side false n k t w} := by
    intro t ht
    have ht' := ha.trans ht.1
    refine ⟨Ioo_subset_Icc_self ht,?_⟩
    exact (orbit12_side_ex hk hn ht' hw).resolve_left fun hl =>
      ht.1.not_le (((orbit12_cut_big hk hn hw ht').mp hl).trans h)
  have hinc := closure_minimal hsub (orbit12_side_fiber false ha (α+1) hk hn hw.2)
  rw [closure_Ioo (lt_add_one α).ne] at hinc
  exact (hinc (show α ∈ Icc α (α+1) from ⟨le_rfl,(lt_add_one α).le⟩)).2

end Selection
