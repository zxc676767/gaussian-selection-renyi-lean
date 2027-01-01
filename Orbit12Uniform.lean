import Orbit12Inverse
import Rank8Copy
import Rank8Width

/-! Uniform widths, padding and deletion of zero labels. -/
noncomputable section
open Real Set
namespace Selection

variable {n d k : ℕ} [NeZero n] [NeZero d] {α w h : ℝ}
  {p : Fin n → ℝ} {q : Fin d → ℝ}

theorem orbit12_uniform (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n) :
    Law (orbit11Uniform n k) ∧ entropy α (orbit11Uniform n k) = log k ∧
      gaussianWidth (orbit11Uniform n k) = orbit11UniformWidth k ∧
      (positiveSupport (orbit11Uniform n k)).card = k := by
  obtain ⟨ht,hu⟩ := (orbit11_uniform_iff (n := n) (p := orbit11Uniform n k)
    (h := log k) ha hk).mpr ⟨hn,rfl,rfl⟩
  exact ⟨ht.1,ht.2.1,orbit11_uniform_width ha ht hk hu,hu.support_card⟩

theorem orbit12_uniform_lt (hk : 0 < k) (hn : k < n) :
    orbit11UniformWidth k < orbit11UniformWidth n := by
  obtain ⟨hp,_,he,hc⟩ := orbit12_uniform (by norm_num : (1:ℝ) < 2) hk hn.le
  have hw := (orbit12_top hp).2
  rw [←he,←orbit12_top_uniform n]
  refine lt_of_le_of_ne hw ?_
  intro he'
  have hm : IsMaxOn gaussianWidth {r | Law r} (orbit11Uniform n k) :=
    isMaxOn_iff.mpr fun _ hq => (orbit12_top hq).2.trans_eq he'.symm
  have hu := simplex_max_uniform (gaussianWidth_strictConcave n) gaussianWidth_perm hp hm
  have hpos : ∀ i, 0 < orbit11Uniform n k i := fun i => by
    rw [hu]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  exact hn.ne (hc.symm.trans (support_all_iff.mp hpos))

omit [NeZero n] [NeZero d] in
theorem SameMasses.size12 (hs : SameMasses p q) :
    (positiveSupport p).card = (positiveSupport q).card := by
  obtain ⟨e,_⟩ := hs
  simpa using Fintype.card_congr e

theorem orbit12_restrict (ha : 1 < α) (hd : d ≤ n)
    (ho : Orbit12Winner false α w p) (hc : (positiveSupport p).card ≤ d) :
    ∃ q : Fin d → ℝ, Orbit12Winner false α w q ∧
      (positiveSupport q).card = (positiveSupport p).card := by
  obtain ⟨q,hq,hs⟩ := rank_copy ho.1 hc
  have hq' := (hs.width_eq ho.1 hq).symm.trans ho.2.1
  refine ⟨q,⟨hq,hq',isMaxOn_iff.mpr ?_⟩,hs.size12.symm⟩
  rintro t ⟨ht,hw⟩
  have htn : (positiveSupport t).card ≤ n := by
    simpa using (positiveSupport t).card_le_univ.trans (by simpa using hd)
  obtain ⟨r,hr,hs'⟩ := rank_copy ht htn
  have hw' := (hs'.width_eq ht hr).symm.trans hw
  have hm : IsMaxOn (entropy α) {r | Law r ∧ gaussianWidth r = w} p := ho.2.2
  exact (hs'.entropy_eq ht hr ha).trans_le
    ((isMaxOn_iff.mp hm r ⟨hr,hw'⟩).trans_eq (hs.entropy_eq ho.1 hq ha))

theorem orbit12_uniform_level (ha : 1 < α) (hk : 0 < k)
    (ho : Orbit12Winner false α (orbit11UniformWidth k) p)
    (hc : (positiveSupport p).card = k) : entropy α p = log k := by
  have hn : k ≤ n := by simpa [hc] using (positiveSupport p).card_le_univ
  obtain ⟨hp,he,hw,_⟩ := orbit12_uniform ha hk hn
  have hm : IsMaxOn (entropy α)
      {r | Law r ∧ gaussianWidth r = orbit11UniformWidth k} p := ho.2.2
  exact le_antisymm ((entropy_le_log_support ho.1 ha).trans_eq (by rw [hc]))
    (he.symm.trans_le (isMaxOn_iff.mp hm _ ⟨hp,hw⟩))

theorem orbit12_uniform_value (ha : 1 < α) (hk : 0 < k)
    (hp : Law p) (he : entropy α p = log k) (hc : (positiveSupport p).card = k) :
    gaussianWidth p = orbit11UniformWidth k := by
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨q,hq,hs⟩ := rank_copy hp hc.le
  have hq' := (hs.entropy_eq hp hq ha).symm.trans he
  have hq'' : q = nearUniform k := by
    ext i
    simpa only [nearUniform,one_div] using (entropy_eq_log_iff hq ha).mp hq' i
  rw [hs.width_eq hp hq,hq'']
  exact orbit12_top_uniform k

end Selection
