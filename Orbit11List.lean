import Orbit11Rows
import Orbit11Recover
import TwoLevelRestrictedGaussian

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {upper : Bool} {α h : ℝ}

/-- Candidates in decreasing order. The first alternative is the
uniform-on-support entropy endpoint. The second uses only one angular
unknown; it is fixed to 1/2 in the two-level case. -/
def orbit11List (upper : Bool) (n : ℕ) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | (p ∈ twoList n α h ∧ ∃ j : ℕ, 0 < j ∧ TwoPattern p j 0) ∨
    ∃ k l m, ∃ hn : k+l+m ≤ n, Orbit11Row upper k l m ∧
      ∃ u, Orbit11Root k l m α h u ∧ p = orbit11Law α h u hn}

theorem orbit11_list_sorted (ha : 1 < α) (hq : p ∈ orbit11List upper n α h) :
    Antitone p := by
  rcases hq with ⟨ht,_⟩|⟨_,_,_,hn,_,_,R,rfl⟩
  · exact ht.2.2.2
  exact R.sorted ha hn

theorem orbit11_flat_log (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    {j : ℕ} (ht : TwoPattern p j 0) :
    h = log j ∧ (positiveSupport p).card = j := by
  obtain ⟨x,y,ht⟩ := ht
  exact ⟨he.symm.trans (ht.emptyEntropy hp ha),by simpa using ht.support_card⟩

theorem orbit11_list_feasible [NeZero n] (ha : 1 < α) (hq : p ∈ orbit11List upper n α h) :
    Law p ∧ entropy α p = h := by
  rcases hq with ⟨ht,_⟩|⟨_,_,_,hn,_,_,R,rfl⟩
  · exact ⟨ht.1,ht.2.1⟩
  exact R.feasible ha hn

theorem orbit11_priced (ha : 1 < α) (hs : PriceSolution α h p v)
    (hc : (positiveMasses p).card ≤ 3) (hr : Orbit11Rule upper p) :
    ∃ q ∈ orbit11List upper n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  rcases orbit11_split hs.law hc with ⟨j,hj,ht⟩|⟨k,l,m,x,y,z,L⟩
  · obtain ⟨q,hq,htq,σ,e⟩ := orbit_pattern ha hs.law hs.level ht
    exact ⟨q,Or.inl ⟨hq,j,hj,htq⟩,σ,e⟩
  obtain ⟨u,R,σ,e⟩ := L.orbit ha hs
  exact ⟨_,Or.inr ⟨k,l,m,L.bound,L.row hr,u,R,rfl⟩,σ,e⟩

end Selection
