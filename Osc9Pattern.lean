import Osc9Valley

noncomputable section
open Real Set
namespace Selection

def Osc9Shape (f : ℝ → ℝ) :=
  ∀ ⦃t x y z⦄, t < x → x < y → y < z → f x < f t → f y < max (f x) (f z)

theorem osc9_pattern {f : ℝ → ℝ} (hc : Continuous f) (hp : Osc9Shape f)
    {S : Set ℝ} (hl : ∀ u ∈ S, f u < 0 → ∃ t < u, 0 < f t)
    {x r : ℝ} (hxs : x ∈ S) (hx : f x < 0) (hxr : x < r) (hr : 0 < f r) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ (∀ u ∈ Ioo a b, f u < 0) ∧
      ∀ u ∈ S, u ∉ Ioo a b → 0 ≤ f u := by
  obtain ⟨l,hlx,hl'⟩ := hl x hxs hx
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' hlx.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f l) from ⟨hx.le,hl'.le⟩)
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc hxr.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f r) from ⟨hx.le,hr.le⟩)
  have hla := lt_of_le_of_ne ha.1 (fun h => hl'.ne ((congrArg f h).trans ha').symm)
  have hax := lt_of_le_of_ne ha.2 (fun h => hx.ne ((congrArg f h.symm).trans ha'))
  have hxb := lt_of_le_of_ne hb.1 (fun h => hx.ne ((congrArg f h).trans hb'))
  refine ⟨a,b,⟨hax,hxb⟩,?_,?_⟩
  · intro u hu
    simpa only [ha',hb',max_self] using hp hla hu.1 hu.2 (ha'.trans_lt hl')
  intro u hu hou
  by_contra! hn
  rcases lt_or_ge u a with h|h
  · obtain ⟨t,htu,ht⟩ := hl u hu hn
    exact not_le_of_gt (hp htu h hax (hn.trans ht)) ((max_lt hn hx).le.trans_eq ha'.symm)
  have hau := lt_of_le_of_ne h (fun e => hn.ne ((congrArg f e.symm).trans ha'))
  have hbu := lt_of_le_of_ne (le_of_not_gt fun e => hou ⟨hau,e⟩)
    (fun e => hn.ne ((congrArg f e.symm).trans hb'))
  exact not_le_of_gt (hp hlx hxb hbu (hx.trans hl')) ((max_lt hx hn).le.trans_eq hb'.symm)

end Selection
