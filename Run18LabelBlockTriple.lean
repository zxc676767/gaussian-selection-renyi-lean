import Orbit11Canon
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

/-! Choose the labels of the three mass classes in order, removing each class from the pool of unused labels. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Finset
variable {x y z : ℝ} {upper : Bool}

abbrev LabelBlock18Triple (n : ℕ) :=
  Σ _ : Finset (Fin n), Σ _ : Finset (Fin n), Finset (Fin n)

def labelblock18Set (n k l m : ℕ) : Finset (LabelBlock18Triple n) :=
  ((univ : Finset (Fin n)).powersetCard k).sigma fun A =>
    ((univ \ A).powersetCard l).sigma fun B =>
      ((univ \ A) \ B).powersetCard m

def labelblock18Ways (n k l m : ℕ) := n.choose k * (n-k).choose l * (n-k-l).choose m

theorem labelblock18_card (n k l m : ℕ) :
    (labelblock18Set n k l m).card = labelblock18Ways n k l m := by
  unfold labelblock18Set labelblock18Ways
  rw [card_sigma,mul_assoc]
  have he (A : Finset (Fin n)) (ha : A ∈ univ.powersetCard k) :
      (((univ \ A).powersetCard l).sigma fun B => ((univ \ A) \ B).powersetCard m).card =
        (n-k).choose l * (n-k-l).choose m := by
    have hc : (univ \ A).card = n-k := by
      rw [card_sdiff (subset_univ A),card_univ,Fintype.card_fin,(mem_powersetCard.mp ha).2]
    rw [card_sigma]
    calc
      _ = ∑ _B ∈ (univ \ A).powersetCard l, (n-k-l).choose m := by
        refine sum_congr rfl fun B hb => ?_
        obtain ⟨hs,ht⟩ := mem_powersetCard.mp hb
        rw [card_powersetCard,card_sdiff hs,hc,ht]
      _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,hc]
  calc
    _ = ∑ _A ∈ (univ : Finset (Fin n)).powersetCard k,
        (n-k).choose l * (n-k-l).choose m := sum_congr rfl he
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

end Selection
