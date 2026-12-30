import RenyiLaw

/-! Two corrected coordinates keep a tangent perturbation in the
same entropy level and the relative interior of its original face. -/
noncomputable section
open Filter
open scoped Topology
namespace Selection

theorem path_mass {n : ℕ} {p : Fin n → ℝ} {i j : Fin n} (hp : Law p)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j) {α : ℝ} (ha : 1 < α)
    {a b : ℝ → ℝ} {d : Fin n → ℝ} (hd : ∑ k, d k = 0)
    (hz : ∀ k, p k = 0 → d k = 0) (ha0 : a 0 = p i) (hb0 : b 0 = p j)
    (hca : ContinuousAt a 0) (hcb : ContinuousAt b 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), a t + b t = p i+p j+t*(d i+d j) ∧
      (a t)^α+(b t)^α = (∑ k, (p k)^α) -
        ∑ k ∈ (Finset.univ.erase i).erase j, (p k+t*d k)^α) :
    let u := fun t k => if k = i then a t else if k = j then b t else p k+t*d k
    u 0 = p ∧ ContinuousAt u 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧
      entropy α (u t) = entropy α p ∧ positiveSupport (u t) = positiveSupport p := by
  let u := fun t k => if k = i then a t else if k = j then b t else p k+t*d k
  have hu : u 0 = p := by
    funext k
    by_cases h : k = i
    · subst k
      simp [u, ha0]
    by_cases e : k = j
    · subst k
      simp [u, h, hb0]
    simp [u, h, e]
  have hc (k : Fin n) : ContinuousAt (fun t => u t k) 0 := by
    by_cases h : k = i
    · simpa only [u, if_pos h] using hca
    by_cases e : k = j
    · simpa only [u, if_neg h, if_pos e] using hcb
    simp only [u, if_neg h, if_neg e]
    exact (continuousAt_id.mul_const (d k)).const_add (p k)
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, 0 ≤ u t k ∧ (0 < u t k ↔ 0 < p k) := by
    apply eventually_all.mpr
    intro k
    rcases (hp.1 k).eq_or_lt with h|h
    · have ei : k ≠ i := fun he => hi.ne (he ▸ h)
      have ej : k ≠ j := fun he => hj.ne (he ▸ h)
      exact Eventually.of_forall fun t => by simp [u, ei, ej, hz k h.symm, ← h]
    have ht : Tendsto (fun t => u t k) (𝓝 0) (𝓝 (p k)) := by
      simpa only [hu] using (hc k).tendsto
    exact (ht.eventually (lt_mem_nhds h)).mono fun _ e => ⟨le_of_lt e, iff_of_true e h⟩
  refine ⟨hu, continuousAt_pi.mpr hc, ?_⟩
  filter_upwards [hv, hs] with t ht he
  let s := (Finset.univ.erase i).erase j
  have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have hsplit (f : Fin n → ℝ) :
      ∑ k, f k = f i + f j + ∑ k ∈ s, f k := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f hm,
      ← add_assoc]
  have hsum (g : ℝ → ℝ) : ∑ k, g (u t k) =
      g (a t) + g (b t) + ∑ k ∈ s, g (p k+t*d k) := by
    rw [hsplit (fun k => g (u t k))]
    have hui : u t i = a t := if_pos rfl
    have huj : u t j = b t := by simp [u,hne.symm]
    rw [hui,huj]
    apply congrArg (fun z : ℝ => g (a t) + g (b t) + z)
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨ekj,hk'⟩ := Finset.mem_erase.mp hk
    simp [u, (Finset.mem_erase.mp hk').1, ekj]
  have hl : Law (u t) := by
    refine ⟨fun k => (ht k).1, ?_⟩
    have hl' : ∑ k, (p k+t*d k) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd, hp.2, mul_zero, add_zero]
    rw [hsplit (fun k => p k+t*d k)] at hl'
    change ∑ k, u t k = 1
    have heq := hsum (fun z => z)
    rw [heq, he.1, mul_add]
    linarith only [hl']
  refine ⟨hl, ?_, ?_⟩
  · rw [entropy_fiber_eq_power hl ha,
      ← (entropy_fiber_eq_power hp ha (entropy α p)).mp rfl,
      hsum (fun z => z^α), he.2, sub_add_cancel]
  ext k
  rw [mem_positiveSupport, mem_positiveSupport]
  exact (ht k).2

end Selection
