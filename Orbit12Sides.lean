import Orbit12Cap
import Orbit12Graph

/-! Compact graphs in (order,width) for the presence of either
support side, uniformly on every compact order range above one. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] {a b α w : ℝ} {p : Fin n → ℝ}

def Orbit12Side (big : Bool) (n k : ℕ) [NeZero n] (α w : ℝ) : Prop :=
  ∃ p : Fin n → ℝ, Orbit12Winner false α w p ∧
    if big then k < (positiveSupport p).card else (positiveSupport p).card ≤ k

theorem orbit12_side_closed (big : Bool) (ha : 1 < a) (hk : 0 < k) (hn : k ≤ n) :
    ∃ C : Set (Fin n → ℝ), IsClosed C ∧ ∀ (p : Fin n → ℝ) (α w : ℝ), a ≤ α →
      w ≤ orbit11UniformWidth k → Orbit12Winner false α w p →
      (p ∈ C ↔ if big then k < (positiveSupport p).card else (positiveSupport p).card ≤ k) := by
  cases big
  · let C := {p : Fin n → ℝ | ∃ s : {s : Finset (Fin n) // s.card ≤ k},
        ∀ i ∉ s.val, p i = 0}
    have hc : IsClosed C := by
      unfold C
      simp_rw [setOf_exists,setOf_forall]
      exact isClosed_iUnion_of_finite fun s => isClosed_iInter fun i =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    refine ⟨C,hc,?_⟩
    intro p α w _ _ hp
    change p ∈ C ↔ (positiveSupport p).card ≤ k
    constructor
    · rintro ⟨s,hs⟩
      have hsub : positiveSupport p ⊆ s.val := fun i hi =>
        Classical.byContradiction fun h => (mem_positiveSupport.mp hi).ne' (hs i h)
      exact (Finset.card_le_card hsub).trans s.property
    intro h
    refine ⟨⟨positiveSupport p,h⟩,fun i hi => ?_⟩
    exact le_antisymm (le_of_not_gt (mt mem_positiveSupport.mpr hi)) (hp.1.1 i)
  let ε := orbit12Floor n (2 * rankU (a-1))
  have hε : 0 < ε := orbit12_floor_pos _ _
  let C := {p : Fin n → ℝ | ∃ s : {s : Finset (Fin n) // k < s.card},
    ∀ i ∈ s.val, ε ≤ p i}
  have hc : IsClosed C := by
    unfold C
    simp_rw [setOf_exists,setOf_forall]
    exact isClosed_iUnion_of_finite fun s => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i)
  refine ⟨C,hc,?_⟩
  intro p α w hg hw hp
  change p ∈ C ↔ k < (positiveSupport p).card
  constructor
  · rintro ⟨s,hs⟩
    have hsub : s.val ⊆ positiveSupport p :=
      fun i hi => mem_positiveSupport.mpr (hε.trans_le (hs i hi))
    exact s.property.trans_le (Finset.card_le_card hsub)
  intro h
  exact ⟨⟨positiveSupport p,h⟩,fun i hi =>
    orbit12_cap_floor hk hn ha hg hw hp h i (mem_positiveSupport.mp hi)⟩

theorem orbit12_side_graph (big : Bool) (ha : 1 < a) (b : ℝ) (hk : 0 < k) (hn : k ≤ n) :
    IsCompact {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ≤ orbit11UniformWidth k ∧
      Orbit12Side big n k z.1 z.2} := by
  obtain ⟨C,hc,he⟩ := orbit12_side_closed big ha hk hn
  let D := {z : ℝ × (Fin n → ℝ) | z.1 ∈ Icc a b ∧
    Orbit12Winner false z.1 (gaussianWidth z.2) z.2}
  have hd : IsCompact D := orbit12_graph n ha b
  have hw : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => gaussianWidth z.2) D :=
    (gaussianWidth_continuous n).comp continuous_snd.continuousOn (fun _ h => h.2.1)
  let E := {z ∈ D | gaussianWidth z.2 ≤ orbit11UniformWidth k} ∩ Prod.snd ⁻¹' C
  have hE : IsCompact E := (hd.of_isClosed_subset
    (hd.isClosed.isClosed_le hw (continuousOn_const (c := orbit11UniformWidth k)))
    (fun _ h => h.1)).inter_right (hc.preimage continuous_snd)
  let f := fun z : ℝ × (Fin n → ℝ) => (z.1,gaussianWidth z.2)
  have hf : ContinuousOn f E := continuous_fst.continuousOn.prod (hw.mono (fun _ h => h.1.1))
  have hS : {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ≤ orbit11UniformWidth k ∧
      Orbit12Side big n k z.1 z.2} = f '' E := by
    ext z
    obtain ⟨α,w⟩ := z
    change (α ∈ Icc a b ∧ w ≤ orbit11UniformWidth k ∧ Orbit12Side big n k α w) ↔ _
    constructor
    · rintro ⟨hα,hw',p,hp,hs⟩
      obtain rfl := hp.2.1
      exact ⟨(α,p),⟨⟨⟨hα,hp⟩,hw'⟩,(he p α _ hα.1 hw' hp).mpr hs⟩,rfl⟩
    rintro ⟨⟨γ,q⟩,⟨⟨⟨hγ,hq⟩,hw'⟩,hC⟩,he'⟩
    change (γ,gaussianWidth q) = (α,w) at he'
    have eq := Prod.mk.inj he'
    rw [←eq.1,←eq.2]
    exact ⟨hγ,hw',q,hq,(he q γ _ hγ.1 hw' hq).mp hC⟩
  rw [hS]
  exact hE.image_of_continuousOn hf

end Selection
