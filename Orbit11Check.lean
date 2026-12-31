import Orbit11Winners
import Orbit11Ranks

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {p v : Fin n → ℝ} {α h x y z : ℝ} {upper : Bool}

/-- A finite test at a supplied vector. The support statistics and
power differences determine the angle. Only the two-level case uses
the additional midpoint in the middle-value test. -/
def Orbit11Check (upper : Bool) (α h : ℝ) (p : Fin n → ℝ) :=
  Law p ∧ entropy α p = h ∧
    ((h = log (positiveSupport p).card ∧
      orbit11UniformWidth (positiveSupport p).card = orbit11Answer upper n α h) ∨
    ∃ k l m : ℕ, k+l+m ≤ n ∧ ∃ x ∈ positiveMasses p, ∃ z ∈ positiveMasses p,
      ∃ y ∈ insert ((x+z)/2) (positiveMasses p), ∃ L : Orbit11Levels p k l m x y z,
      let u := orbit11Fraction l α x y z
      let d := orbit11Direct k l m α h u
      0 < d ∧ p = L.block.ray u d ∧ orbit11Value k l m u d = orbit11Answer upper n α h)

variable [NeZero n]

theorem Orbit11Levels.check (L : Orbit11Levels p k l m x y z)
    (ha : 1 < α) (hs : PriceSolution α h p v)
    (he : gaussianWidth p = orbit11Answer upper n α h)
    (hy : y ∈ insert ((x+z)/2) (positiveMasses p)) : Orbit11Check upper α h p := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  have hx := mem_positiveMasses.mpr
    ⟨i,((L.pos.trans L.low).trans L.top).trans_eq hi.symm,hi⟩
  have hz := mem_positiveMasses.mpr ⟨j,L.pos.trans_eq hj.symm,hj⟩
  obtain ⟨R,hr⟩ := L.priced ha hs
  refine ⟨hs.law,hs.level,Or.inr ⟨_,_,_,L.bound,x,hx,z,hz,y,hy,L,?_⟩⟩
  dsimp only
  rw [orbit11_direct_scale R.shape ha (R.scale ha)]
  refine ⟨(R.scale ha).1,hr,?_⟩
  rw [hr,L.block.arc_value R.shape (R.scale ha).1] at he
  exact he

theorem orbit11_priced_check (ha : 1 < α) (hs : PriceSolution α h p v)
    (hc : (positiveMasses p).card ≤ 3)
    (he : gaussianWidth p = orbit11Answer upper n α h) :
    Orbit11Check upper α h p := by
  rcases orbit11_split hs.law hc with ⟨j,hj,ht⟩|⟨k,l,m,x,y,z,L⟩
  · obtain ⟨h₁,h₂⟩ := orbit11_flat_log ha hs.law hs.level ht
    obtain ⟨q,hq,hj',σ,hσ⟩ := orbit_pattern ha hs.law hs.level ht
    have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
    rw [hw,orbit11_uniform_width ha hq hj hj'] at he
    exact ⟨hs.law,hs.level,Or.inl ⟨by rw [h₂,h₁],by rw [h₂,he]⟩⟩
  rcases Nat.eq_zero_or_pos l with hl|hl
  · exact (orbit11_two L.left L.right (L.two hl)).check ha hs he (Finset.mem_insert_self _ _)
  obtain ⟨i,hi⟩ := L.exists_b hl
  exact L.check ha hs he (Finset.mem_insert_of_mem
    (mem_positiveMasses.mpr ⟨i,(L.pos.trans L.low).trans_eq hi.symm,hi⟩))

theorem orbit11_flat_value (ha : 1 < α) (hp : Law p)
    (he : entropy α p = log (positiveSupport p).card) :
    gaussianWidth p = orbit11UniformWidth (positiveSupport p).card := by
  let k := (positiveSupport p).card
  have hk : 0 < k := support_pos hp
  let x := (k:ℝ)⁻¹
  have hx : 0 < x := inv_pos.mpr (Nat.cast_pos.mpr hk)
  have hu := (entropy_eq_log_support_iff hp ha).mp he
  have he' : massClass p x = positiveSupport p := by
    ext i
    exact ⟨fun h => mem_positiveSupport.mpr (hx.trans_eq (mem_massClass.mp h).symm),fun h =>
      mem_massClass.mpr (hu i h)⟩
  have ht : TwoPattern p k 0 := by
    refine ⟨x,x/2,by linarith,by linarith,by rw [he'],?_,?_⟩
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      have hv := mem_massClass.mp hi
      have h₀ : 0 < p i := by linarith
      have h₁ : p i = x := hu i (mem_positiveSupport.mpr h₀)
      linarith
    intro i
    rcases (hp.1 i).eq_or_lt with h|h
    · exact Or.inr (Or.inr h.symm)
    exact Or.inl (hu i (mem_positiveSupport.mpr h))
  obtain ⟨q,hq,hj',σ,hσ⟩ := orbit_pattern ha hp he ht
  exact ((congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)).trans
    (orbit11_uniform_width ha hq hk hj')

theorem Orbit11Check.value (ha : 1 < α) (hc : Orbit11Check upper α h p) :
    gaussianWidth p = orbit11Answer upper n α h := by
  rcases hc with ⟨hp,he,hflat|hother⟩
  · exact (orbit11_flat_value ha hp (he.trans hflat.1)).trans hflat.2
  obtain ⟨k,l,m,_,x,_,z,_,y,_,L,hd,hr,hw⟩ := hother
  exact ((congrArg gaussianWidth hr).trans (L.block.arc_value (L.fraction ha) hd)).trans hw

end Selection
