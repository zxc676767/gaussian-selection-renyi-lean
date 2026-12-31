import Triad11Points
import Triad11Origin
import Triad11Center
import Triad11Ratios
import Triad11Box

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {β L t : ℝ}

theorem triad11_moments (hp : Law u) (hs : (positiveSupport u).card = 3)
    (hv : ∀ i, 0 < u i → c i ∈ Icc (-0.0001) 0)
    (hc : ∀ i, 0 < u i → u i = gaussianJ u c (c i))
    (ht : t ∈ Icc 0 0.0001) :
    Triad11Moments (gaussianJ u c) t := by
  have hy : -t ∈ Icc (-0.0001:ℝ) 0 := ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := triad11_tube hp hs hv hy (by norm_num)
  obtain ⟨hE,hd⟩ := triad11_E_initial
  have hB := triad11_B_initial
  have hC := sharp10_C_origin
  have hD := sharp10_D_origin
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact triad11_zeroth hp hs hv hc hy
  · constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,hB.1,hB.2]
  · constructor <;> linarith only [(abs_le.mp h2).1,(abs_le.mp h2).2,hC.1,hC.2]
  · constructor <;> linarith only [(abs_le.mp h3).1,(abs_le.mp h3).2,hD.1,hD.2]
  · constructor <;> linarith only [(abs_le.mp h4).1,(abs_le.mp h4).2,hE.1,hE.2]
  constructor <;> linarith only [(abs_le.mp h5).1,(abs_le.mp h5).2,hd.1,hd.2]

set_option maxHeartbeats 500000 in
theorem triad11_exclude {J : ℝ → ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) L, Triad11Moments J t) :
    ¬Triad11Points β J L := by
  rintro ⟨⟨b,hb,hβ⟩,a,ha,d,hd,hf⟩
  have hq' := (hm b (Ioo_subset_Icc_self hb)).ratios.1
  obtain ⟨hq,hr,hs,ht⟩ := (hm a ha).ratios
  apply not_lt_of_ge hf
  apply triad11_safe_box
  · refine cert8_bracket (l := 2294) (u := 2310) (d := 10000) (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hq'.1,hq'.2,hβ])
  · exact hd
  · refine cert8_bracket (l := 7690) (u := 7706) (d := 10000) (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hq.1,hq.2])
  · refine cert8_bracket (l := 3632) (u := 3649) (d := 10000) (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hr.1,hr.2])
  · refine cert8_bracket (l := -85) (u := -53) (d := 10000) (by norm_num) ?_ ?_
    all_goals (push_cast; linarith only [hs.1,hs.2])
  refine cert8_bracket (l := -1360) (u := -830) (d := 10000) (by norm_num) ?_ ?_
  all_goals (push_cast; linarith only [ht.1,ht.2])

theorem triad11_width (hp : Law u) (hs : (positiveSupport u).card = 3)
    (hv : ∀ i, 0 < u i → c i ∈ Icc (-L) 0)
    (hc : ∀ i, 0 < u i → u i = gaussianJ u c (c i))
    (hf : Triad11Points β (gaussianJ u c) L) : 0.0001 < L := by
  by_contra! h
  have hv' (i) (hi : 0 < u i) : c i ∈ Icc (-0.0001) 0 :=
    ⟨(neg_le_neg h).trans (hv i hi).1,(hv i hi).2⟩
  exact triad11_exclude (fun t ht => triad11_moments hp hs hv' hc ⟨ht.1,ht.2.trans h⟩) hf

end Selection
