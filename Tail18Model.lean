import Tail18Last

/-! Exact masses and the precise number of labeled solutions at both
extremes in the last band. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ} {a h D : ℝ}

def tail18Law (n : ℕ) (a h : ℝ) (i j : Fin n) :=
  let t := full18Head (n-1) 1 a h
  if j = i then 1-t else t/(↑(n-1 : ℕ) : ℝ)

theorem tail18_model (ha : 1 < a) (hp : Law p) (he : entropy a p = h)
    (ht : TwoPattern p (n-1) 1) (hn : 1 < n) :
    1-full18Head (n-1) 1 a h < full18Head (n-1) 1 a h/(↑(n-1 : ℕ) : ℝ) ∧
    ∃ i, p = tail18Law n a h i := by
  obtain ⟨x,y,ht⟩ := ht
  have hk : 0 < n-1 := by omega
  obtain ⟨z,hz,hx,hy⟩ := ht.root hk (by decide) ha hp he
  have hh := full18_sublevel hk (by decide) ha hz
  have hl := hz.order hk (by decide)
  simp only [Nat.cast_one,div_one] at hy hl
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ht.2.2.2.1
  rw [hh]
  refine ⟨hl,i,?_⟩
  have hfull := support_all_iff.mpr (ht.support_card.trans (by omega : n-1+1=n))
  ext j
  rw [tail18Law,hh]
  by_cases hij : j = i
  · rw [if_pos hij]
    exact (mem_massClass.mp (show j ∈ massClass p y by simp [hi,hij])).trans hy
  rw [if_neg hij]
  rcases ht.2.2.2.2 j with hj|hj|hj
  · exact hj.trans hx
  · have hm := mem_massClass.mpr hj
    rw [hi,Finset.mem_singleton] at hm
    exact (hij hm).elim
  exact ((hfull j).ne' hj).elim

theorem tail18_swap (n : ℕ) (a h : ℝ) (i j : Fin n) :
    tail18Law n a h j = tail18Law n a h i ∘ Equiv.swap i j := by
  let σ := Equiv.swap i j
  have hσ : σ j = i := Equiv.swap_apply_right i j
  funext k
  have he : σ k = i ↔ k = j := by rw [←hσ]; exact σ.injective.eq_iff
  change tail18Law n a h j k = tail18Law n a h i (σ k)
  simp only [tail18Law,he]

theorem tail18_injective
    (hh : 1-full18Head (n-1) 1 a h < full18Head (n-1) 1 a h/(↑(n-1 : ℕ) : ℝ)) :
    Function.Injective (tail18Law n a h) := by
  intro i j he
  by_contra hij
  have hq := congrFun he i
  simp only [tail18Law,hij,if_true,if_false] at hq
  exact hh.ne hq

variable [NeZero n]

theorem tail18_permute (ho : Orbit11Opt true a h q) (σ : Equiv.Perm (Fin n)) :
    Orbit11Opt true a h (q ∘ σ) := by
  refine ⟨law_comp_perm ho.1 σ,(entropy_permute _ _ _).trans ho.2.1,?_⟩
  apply isMaxOn_iff.mpr
  intro x hx
  exact (isMaxOn_iff.mp (show IsMaxOn gaussianWidth {r | Law r ∧ entropy a r = h} q from ho.2.2)
    x hx).trans_eq (gaussianWidth_perm q σ).symm

theorem Tail18Last.both (H : Tail18Last n a h D) :
    {p : Fin n → ℝ | Orbit11Opt true a h p} = range (tail18Law n a h) ∧
    {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) ∧
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = n ∧
    {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n := by
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) true H.order H.feasible
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) false H.order H.feasible
  obtain ⟨hl,i,hi⟩ := tail18_model H.order hq.1 hq.2.1 (H.small_orbit hq) H.dim
  obtain ⟨hr,_,k,hk⟩ := full18_model H.order hp.1 hp.2.1 (H.large hp) H.dim
  have hu : {p : Fin n → ℝ | Orbit11Opt true a h p} = range (tail18Law n a h) := by
    ext r
    constructor
    · intro hq'
      change Orbit11Opt true a h r at hq'
      obtain ⟨j,hj⟩ := (tail18_model H.order hq'.1 hq'.2.1 (H.small_orbit hq') H.dim).2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [tail18_swap n a h i j,←hi]
    exact tail18_permute hq _
  have hv : {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) := by
    ext r
    constructor
    · intro hp'
      change Orbit11Opt false a h r at hp'
      obtain ⟨j,hj⟩ := (full18_model H.order hp'.1 hp'.2.1 (H.large hp') H.dim).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap n a h k j,←hk]
    exact full18_permute hp _
  refine ⟨hu,hv,?_,?_⟩
  · rw [hu,←image_univ,ncard_image_of_injective _ (tail18_injective hl),ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [hv,←image_univ,ncard_image_of_injective _ (full18_injective H.dim hr),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection

