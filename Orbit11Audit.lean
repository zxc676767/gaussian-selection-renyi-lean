import Orbit11Check
import Orbit11UniqueRay

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} [NeZero n] {p : Fin n → ℝ} {α h u : ℝ} {upper : Bool}

theorem Orbit11Opt.stationary (ha : 1 < α) (ho : Orbit11Opt upper α h p) :
    ∃ v, PriceSolution α h p v ∧ (positiveMasses p).card ≤ 3 ∧
      gaussianWidth p = orbit11Answer upper n α h := by
  rcases ho with ⟨hp,he,hm⟩
  cases upper
  · have hmin : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := hm
    have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact isMinOn_iff.mp hmin q ⟨hq.1,hq.2.1⟩
    obtain ⟨v,hv⟩ := min_solution ha hp he hmin
    exact ⟨v,hv,((theorem21 ha hp he).minimum hl).1,
      (orbit11_min_answer ha hp he hmin).symm⟩
  have hmax : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p := hm
  have hl : IsLocalMaxOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hmax q ⟨hq.1,hq.2.1⟩
  obtain ⟨v,hv⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inr hl))
  exact ⟨v,hv,((theorem21 ha hp he).maximum hl).1,
    (orbit11_max_answer ha hp he hmax).symm⟩

theorem orbit11_check_iff (ha : 1 < α) :
    Orbit11Check upper α h p ↔ Orbit11Opt upper α h p := by
  constructor
  · intro hc
    have hv := hc.value ha
    refine ⟨hc.1,hc.2.1,?_⟩
    cases upper
    · exact (orbit11_min_test ha hc.1 hc.2.1).mpr hv
    exact (orbit11_max_test ha hc.1 hc.2.1).mpr hv
  intro ho
  obtain ⟨v,hs,h3,he⟩ := ho.stationary ha
  exact orbit11_priced_check ha hs h3 he

theorem Orbit11Strip.winner_root (S : Orbit11Strip upper n k l m h)
    (ha : 1 < α) (hl : 0 < l) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : orbit11Track k l m α h u = orbit11Answer upper n α h) :
    Orbit11Root k l m α h u := by
  have ho : Orbit11Opt upper α h (orbit11Point α h u S.1) := (orbit11_opt_iff ha).mpr
    ⟨_,_,_,S,u,hu,he,Equiv.refl _,rfl⟩
  obtain ⟨v,hs,_⟩ := ho.stationary ha
  rcases S.2.2 with ⟨_,h₀,_⟩|⟨hm,lo,hi,_⟩
  · exact (hl.ne' h₀).elim
  have H : Orbit11Shape k l m u := ⟨S.2.1,hm,hu.1,hu.2⟩
  rw [orbit11Point,if_neg hm.ne',orbit11_direct_eq H ha lo hi] at hs
  exact ⟨H,lo,hi,fun h => (hl.ne' h).elim,
    fun _ => (Orbit11Block.canon S.1).forced H hl hs⟩

end Selection
