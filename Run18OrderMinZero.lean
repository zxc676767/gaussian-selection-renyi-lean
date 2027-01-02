import Run18OrderMinContinuous

/-! The two actual minima vanish precisely on the Borel event defined by projection. This includes the empty set of pairs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ} {z : ℕ × ℕ}
open scoped Classical

theorem ordermin18_nonneg (hb : 0 < p.2) (E : Set (ℕ × ℕ)) (x y : ℝ) :
    0 ≤ ordermin18F n E x y p := by
  by_cases he : (ordermin18Pairs n E).Nonempty
  · obtain ⟨z,_,hz,_⟩ := ordermin18_pair he x y p
    exact (orderhit18_nonneg (n:=n) hb z.1 z.2 x y p.1).trans_eq hz.symm
  simp [ordermin18F,he]

theorem ordermin18_zero (ha : 0 < a) (hc : a ≤ c)
    (hx : 0 < x) (hxy : x < y) (hy : y < log n) :
    ordermin18M n E x y a c = 0 ↔ (x,y) ∈ orderhit18Region n E a c := by
  obtain ⟨p,hp,hm,hl⟩ := ordermin18_attain (n:=n) ha hc hxy.le E
  have hb : 0 < p.2 := ha.trans_le hp.2.1
  rw [hm,orderhit18_mem]
  constructor
  · intro hz
    have he : (ordermin18Pairs n E).Nonempty := by
      by_contra he
      simp [ordermin18F,he] at hz
    obtain ⟨z,hz',heq,_⟩ := ordermin18_pair he x y p
    exact ⟨hx,hxy,hy,z,hz',p.1,⟨hx.le.trans hp.1.1,hp.1.2.trans hy.le⟩,
      p.2,hp.2,(heq.symm.trans hz).le⟩
  rintro ⟨_,_,_,z,hz,u,_,b,hb',hw⟩
  have hu := (orderhit18_identify (ha.trans_le hb'.1) hx hy hxy hw).1
  have he : (ordermin18Pairs n E).Nonempty := ⟨z,ordermin18_mem.mpr hz⟩
  obtain ⟨_,_,_,hr⟩ := ordermin18_pair he x y (u,b)
  exact le_antisymm ((hl (u,b) ⟨Ioo_subset_Icc_self hu,hb'⟩).trans ((hr z hz).trans hw))
    (ordermin18_nonneg hb E x y)

end Selection
