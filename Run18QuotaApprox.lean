import Run18QuotaTwo
import Run18QuotaDistance

/-! Dominating a binary law in power sums at orders just above one
controls the actual Gaussian width. No derivative at order one is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {u : ℝ} {p : Fin n → ℝ}

def Quota18Powers {n : ℕ} (p : Fin n → ℝ) (u : ℝ) :=
  ∀ a : ℝ, 1 < a → (a-1)*(1+log n) ≤ 1/400 → u^a+(1-u)^a ≤ ∑ i, (p i)^a

theorem quota18_approx (hn : 1 < n) (hp : Law p) (hu : u ∈ Ioo (0:ℝ) (1/2))
    (he : Quota18Powers p u) {d : ℝ} (hd : 0 < d) :
    ∃ q r : Fin n → ℝ, Law q ∧ Law r ∧ gaussianWidth p ≤ gaussianWidth q ∧
      dist q r ≤ d ∧ gaussianWidth r ≤ √2 * bin18G u := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have hh : 0 < -log (1-u) :=
    neg_pos.mpr (log_neg (by linarith only [hu.2]) (by linarith only [hu.1]))
  obtain ⟨b,hb,hs,hg,hr⟩ := quota18_small hn hd hh
  have ha := lt_add_of_pos_right 1 hb
  have h1 : (1+b-1)*(1+log n) ≤ 1/400 := by simpa using hs
  have h2 : tail18Gap n (1+b-1) ≤ -log (1-u) := by simpa using hg
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨q,hq,hw,_⟩ := quota18_capture hp hij hu ha (he _ ha h1)
  obtain ⟨k,l,hkl,ht,hx⟩ := quota18_front hn hij hu ha h1 h2 hq
  rw [add_sub_cancel_left] at hx
  refine ⟨q,quota18Vec k l (1-q k),hq.1,quota18_vec_law _ _
    ⟨ht.1.le,sub_le_self _ (hq.1.1 k)⟩,hw,?_,quota18_vec_width hkl hu ht⟩
  have ht' : 0 < tail18Radius b := exp_pos _
  refine (quota18_distance hq.1 hkl (by positivity) hx).trans ?_
  have hn0 : (0:ℝ) < n := by positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ n*d := mul_le_mul_of_nonneg_left hr hn0.le
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hn0.le hd.le) (sub_nonneg.mpr hn')]

end Selection
