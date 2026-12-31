import Orbit11List
import Orbit11Station
import Full10Closed

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem orbit11_local_min (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    ∃ q ∈ orbit11List false n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨v,hv⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inl hm))
  obtain ⟨hc,hr⟩ := (theorem21 ha hp he).minimum hm
  exact orbit11_priced ha hv hc hr

theorem orbit11_local_max (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMaxOn gaussianWidth (full10Face α h p) p) :
    ∃ q ∈ orbit11List true n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨v,hv⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inr hm))
  obtain ⟨hc,hr⟩ := (theorem21 ha hp he).maximum hm
  exact orbit11_priced ha hv hc hr

omit [NeZero n] in
theorem orbit11_uniform_face (ha : 1 < α) (hp : Law p)
    (he : entropy α p = log (positiveSupport p).card)
    {q : Fin n → ℝ} (hq : q ∈ full10Face α (entropy α p) p) : q = p := by
  have heq : entropy α q = log (positiveSupport q).card := by
    rw [hq.2.2,hq.2.1,he]
  have h₁ := (entropy_eq_log_support_iff hq.1 ha).mp heq
  have h₂ := (entropy_eq_log_support_iff hp ha).mp he
  rw [hq.2.2] at h₁
  ext i
  by_cases hi : i ∈ positiveSupport p
  · exact (h₁ i hi).trans (h₂ i hi).symm
  have hq' : i ∉ positiveSupport q := by rwa [hq.2.2]
  rw [mem_positiveSupport,not_lt] at hi hq'
  exact (le_antisymm hq' (hq.1.1 i)).trans (le_antisymm (hp.1 i) hi)

theorem orbit11_list_stationary {upper : Bool} (ha : 1 < α)
    (hq : p ∈ orbit11List upper n α h) : Full10Stationary α h p := by
  rcases hq with ⟨ht,j,_,x,y,hxy⟩|⟨_,_,_,hn,_,_,R,rfl⟩
  · have he : entropy α p = log (positiveSupport p).card := by
      rw [hxy.support_card,Nat.add_zero]
      exact hxy.emptyEntropy ht.1 ha
    apply full10_local_stationary ha ht.1
    left
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hs := orbit11_uniform_face ha ht.1 he (show q ∈ full10Face α (entropy α p) p by
      rw [ht.2.1]; exact hq)
    exact le_of_eq (congrArg gaussianWidth hs.symm)
  exact (R.priced ha (Orbit11Block.canon hn)).full10_stationary ha

end Selection
