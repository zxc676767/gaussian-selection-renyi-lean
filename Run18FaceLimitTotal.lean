import Run18FaceLimitEdge

/-! Proposition 34 with k = j+1. The open uppermost band is stated
separately. In every other band there is a unique limiting small
mass and a unique gap, and the limits hold for every selection. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem proposition34 {n : ℕ} [NeZero n] (hn : 1 < n) :
    (∀ h ∈ Ioo (log (n-1:ℕ)) (log n), ∀ᶠ s : ℝ in 𝓝[>] 1,
      {p : Fin n → ℝ | Orbit11Opt true s h p} = range (tail18Law n s h) ∧
      {p : Fin n → ℝ | Orbit11Opt false s h p} = range (full18Law n s h) ∧
      {p : Fin n → ℝ | Orbit11Opt true s h p}.ncard = n ∧
      {p : Fin n → ℝ | Orbit11Opt false s h p}.ncard = n) ∧
    ∀ j : ℕ, 0 < j → j+1 < n → ∀ h ∈ Ioc (log j) (log ((j:ℝ)+1)),
      (∀ᶠ s : ℝ in 𝓝[>] 1,
        {p : Fin n → ℝ | Orbit11Opt false s h p} = range (full18Law n s h) ∧
        {p : Fin n → ℝ | Orbit11Opt false s h p}.ncard = n ∧
        ∀ p : Fin n → ℝ, Orbit11Opt true s h p →
          ∃ x y z, Orbit11Levels p j 1 (n-j-1) x y z ∧
            z < exp (-(1/(25*(s-1))))/n ∧ exp (-(1/(25*(s-1))))/n ≤ y) ∧
      ∃! u, u ∈ Ioc 0 (continuity18R j) ∧ continuity18B j u = h ∧
        ∃! v, 0 ≤ v ∧ threshold18W j v = u ∧
          (v = 0 ↔ h = log ((j:ℝ)+1)) ∧
          ∀ (p : ℝ → Fin n → ℝ) (x y z : ℝ → ℝ),
            (∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
              Orbit11Levels (p s) j 1 (n-j-1) (x s) (y s) (z s)) →
            Tendsto (fun s => (x s,y s,z s)) (𝓝[>] 1) (𝓝 (continuity18A j u,u,0)) ∧
            Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
              (𝓝 (-(winning18C ((j:ℝ)+1))*(facelimit18C j h u v)^2)) := by
  refine ⟨fun _ hh => continuity18_high hn hh,?_⟩
  intro j hj hjn h hh
  obtain ⟨u,⟨hu,he⟩,hx⟩ := continuity18_root hj hh
  obtain ⟨v,⟨hv,hv'⟩,hy⟩ := threshold18_root hj hu
  refine ⟨(continuity18_leading hj hjn hh).1,
    u,⟨hu,he,v,⟨hv,hv',?_,?_⟩,fun w hw => hy w ⟨hw.1,hw.2.1⟩⟩,
      fun r hr => hx r ⟨hr.1,hr.2.1⟩⟩
  · rw [threshold18_zero_iff hj hv',← he,← (continuity18_edge hj).2]
    exact ((continuity18_mono hj).injOn.eq_iff (Ioc_subset_Icc_self hu)
      (right_mem_Icc.mpr (hu.1.le.trans hu.2))).symm
  intro p x y z ho
  exact ⟨continuity18_limit hj hjn hh hu he ho,facelimit18_rate hj hjn hh hu he hv hv' ho⟩

end Selection
