import Run18SpreadFull

/-! The whole minimizing set and the exact number of labelled laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

def Spread18Minimum (n : ℕ) [NeZero n] (a h : ℝ) : Prop :=
  (1:ℝ)/n < full18Head 1 (n-1) a h ∧ full18Head 1 (n-1) a h < 1 ∧
  {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) ∧
  {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n

theorem spread18_minimum [NeZero n] (ha : 1 < a) (hn : 3 ≤ n)
    (hh' : h ∈ Ioo 0 (log 2)) (hK : 10 ≤ bandtest18K h)
    (hE : regime18E n (bandtest18K h) ≤ 1/10) (hg : Spread18Test n a h)
    (hb : a-1 ≤ 1/37) : Spread18Minimum n a h := by
  have hh := lowends18_entropy hn hh'
  have hshape (p : Fin n → ℝ) (ho : Orbit11Opt false a h p) :=
    spread18_full ha hn hh' hK hE hg ho (spread18_two ha hb ho)
  have hn : 1 < n := by omega
  obtain ⟨q,hq⟩ := orbit12_achieved (n := n) false ha (Ioo_subset_Icc_self hh)
  obtain ⟨hl,hu,i,hi⟩ := full18_model ha hq.1 hq.2.1 (hshape q hq) hn
  have hs : {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) := by
    ext p
    constructor
    · intro hp
      have ht := hshape p hp
      obtain ⟨j,hj⟩ := (full18_model ha hp.1 hp.2.1 ht hn).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap n a h i j,←hi]
    exact full18_permute hq _
  refine ⟨hl,hu,hs,?_⟩
  rw [hs,←image_univ,ncard_image_of_injective _ (full18_injective hn hl),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection
