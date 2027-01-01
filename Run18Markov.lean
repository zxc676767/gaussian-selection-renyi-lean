import Min12Pair

/-! Weak endpoint data suffice when the last derivative is strictly
positive. In particular equality at all three interpolation nodes
forces a strict sign in the interior. -/
noncomputable section
open Set Real
namespace Selection
variable {f g k : ℝ → ℝ} {a b c d : ℝ}

theorem arc18_weak_mvt (hf : Min12Weighted f g) (hab : a < b) :
    ∃ t ∈ Ioo a b, (f a ≤ f b → 0 ≤ g t) ∧ (f b ≤ f a → g t ≤ 0) := by
  have hh (s : ℝ) : HasDerivAt f (deriv f s) s := by
    obtain ⟨w,_,hw⟩ := hf s
    rwa [hw.deriv]
  obtain ⟨t,ht,hz⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (fun s _ => (hh s).continuousAt.continuousWithinAt) (fun s _ => hh s)
  obtain ⟨w,hw,hw'⟩ := hf t
  rw [hw'.deriv] at hz
  refine ⟨t,ht,fun h => le_of_mul_le_mul_left ?_ hw,fun h => le_of_mul_le_mul_left ?_ hw⟩
  · rw [mul_zero,hz]
    exact div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hab).le
  rw [mul_zero,hz]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hab).le

theorem arc18_markov (hf : Min12Weighted f g) (hg : Min12Weighted g k)
    (hk : ∀ t, ∃ v, HasDerivAt k v t ∧ (t ∈ Ioo a d → 0 < v))
    (hab : a < b) (hbc : b < c) (hcd : c < d) (ha : f a = 0)
    (hb : f b ≤ 0) (hd : f d ≤ 0) : f c < 0 := by
  by_contra! hc
  obtain ⟨x,hx,_,hx'⟩ := arc18_weak_mvt hf hab
  obtain ⟨y,hy,hy',_⟩ := arc18_weak_mvt hf hbc
  obtain ⟨z,hz,_,hz'⟩ := arc18_weak_mvt hf hcd
  have hg1 := hx' (hb.trans_eq ha.symm)
  have hg2 := hy' (hb.trans hc)
  have hg3 := hz' (hd.trans hc)
  obtain ⟨r,hr,hr',_⟩ := arc18_weak_mvt hg (hx.2.trans hy.1)
  obtain ⟨s,hs,_,hs'⟩ := arc18_weak_mvt hg (hy.2.trans hz.1)
  have hk1 := hr' (hg1.trans hg2)
  have hk2 := hs' (hg3.trans hg2)
  have hM : Min12Weighted k (deriv k) := by
    intro t
    obtain ⟨v,hv,_⟩ := hk t
    exact ⟨1,one_pos,by rwa [one_mul,hv.deriv]⟩
  obtain ⟨t,ht,_,ht'⟩ := arc18_weak_mvt hM (hr.2.trans hs.1)
  obtain ⟨v,hv,hh⟩ := hk t
  have hh' := ht' (hk2.trans hk1)
  rw [hv.deriv] at hh'
  exact not_le_of_gt (hh ⟨hx.1.trans (hr.1.trans ht.1),ht.2.trans (hs.2.trans hz.2)⟩) hh'

end Selection
