import Triad11Raw
import Triad11Box
import Triad11Points

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c t : ℝ}

def Triad11Good (J : ℝ → ℝ) (t : ℝ) : Prop :=
  triad11Q J t ∈ Icc (0.7690:ℝ) 0.7706 ∧
  triad11R J t ∈ Icc (0.3632:ℝ) 0.3649 ∧
  triad11U J t ∈ Icc (-0.0085:ℝ) (-0.0053) ∧
  triad11V J t ∈ Icc (-0.136:ℝ) (-0.083)

set_option maxHeartbeats 900000 in
theorem triad11_small_drift (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (ht : |t| ≤ 0.004) :
    let J := triad11Sym a b c
    |triad11Q J t-triad11Q J 0| ≤ 0.12*|t| ∧
    |triad11R J t-triad11R J 0| ≤ 0.19*|t| := by
  let v : Triad11Vec := ![a,b,c]
  let J := triad11Sym a b c
  let M := gaussianM (nearUniform 3) v
  let Q := triad11Q J
  let R := triad11R J
  let U := triad11U J
  have hQ (s : ℝ) : HasDerivAt Q (M s*((2*Q s-1)*Q s-R s)) s := by
    convert triad11_jet triad11N v 1 (gaussianJ_thrice triad11N v (-s)) using 1
    norm_num [Q,R,J,v,M,triad11Q,triad11R,triad11J3,triad11Sym]
  have hR (s : ℝ) : HasDerivAt R (M s*((3*Q s-2)*R s-U s)) s := by
    convert triad11_jet triad11N v 2 (triad11_fourth triad11N v (-s)).2.differentiableAt using 1
    norm_num [Q,R,U,J,v,M,triad11R,triad11U,triad11J4,triad11Sym]
  have he (s) (hs : |s| ≤ 0.004) : Triad11Spread J (-s) :=
    triad11_spread hz hr (by rwa [abs_neg])
  have hd (s) (hs : |s| ≤ 0.004) :
      |M s*((2*Q s-1)*Q s-R s)| ≤ 0.12 ∧ |M s*((3*Q s-2)*R s-U s)| ≤ 0.19 := by
    have h := he s hs
    have hm : M s ∈ Icc (0:ℝ) 1.29 := by
      refine ⟨(gaussianM_pos triad11N v s).le,?_⟩
      change deriv J (-s)/J (-s) ≤ _
      rw [div_le_iff₀ (show 0 < J (-s) by linarith only [h.1.1])]
      linarith only [h.1.1,h.2.1.2]
    exact triad11_drift hm h.ratios.1 h.ratios.2.1 h.ratios.2.2.1
  exact ⟨triad11_small_move hQ (le_refl |t|) (fun s h => (hd s (h.trans ht)).1),
    triad11_small_move hR (le_refl |t|) (fun s h => (hd s (h.trans ht)).2)⟩

theorem triad11_good (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (ht : |t| ≤ 0.004) : Triad11Good (triad11Sym a b c) t := by
  let J := triad11Sym a b c
  let Q := triad11Q J
  let R := triad11R J
  have h0 : Q 0 ∈ Icc (0.76977:ℝ) 0.76984 ∧ R 0 ∈ Icc (0.36403:ℝ) 0.36407 :=
    (triad11_seed hz hr).ratios
  have hd : |Q t-Q 0| ≤ 0.12*|t| ∧ |R t-R 0| ≤ 0.19*|t| := triad11_small_drift hz hr ht
  have h1 := abs_le.mp hd.1
  have h2 := abs_le.mp hd.2
  have he : Triad11Spread J (-t) := triad11_spread hz hr (by rwa [abs_neg])
  refine ⟨?_,?_,he.ratios.2.2⟩
  · change Q t ∈ _
    constructor <;> linarith only [ht,h1.1,h1.2,h0.1.1,h0.1.2]
  change R t ∈ _
  constructor <;> linarith only [ht,h2.1,h2.2,h0.2.1,h0.2.2]

set_option maxHeartbeats 500000 in
theorem triad11_good_exclude {J : ℝ → ℝ} {β L : ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) L, Triad11Good J t) :
    ¬Triad11Points β J L := by
  rintro ⟨⟨b,hb,hβ⟩,a,ha,d,hd,hf⟩
  have hq' := (hm b (Ioo_subset_Icc_self hb)).1
  obtain ⟨hq,hr,hs,ht⟩ := hm a ha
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

end Selection
