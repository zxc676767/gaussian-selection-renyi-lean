import Run18ContinuityLimit
import Run18ContinuityBands

/-! Shape and mass convergence in Proposition 34. The logarithmic rate
of the vanishing coordinate is a distinct, stronger conclusion. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem continuity18_leading {j n : ℕ} [NeZero n] {h : ℝ}
    (hj : 0 < j) (hn : j+1 < n) (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1))) :
    (∀ᶠ a : ℝ in 𝓝[>] 1,
      {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n ∧
      ∀ p : Fin n → ℝ, Orbit11Opt true a h p →
        ∃ x y z, Orbit11Levels p j 1 (n-j-1) x y z ∧
          z < exp (-(1/(25*(a-1))))/n ∧ exp (-(1/(25*(a-1))))/n ≤ y) ∧
    ∃! u, u ∈ Ioc 0 (continuity18R j) ∧ continuity18B j u = h ∧
      ∀ (p : ℝ → Fin n → ℝ) (x y z : ℝ → ℝ),
        (∀ᶠ a in 𝓝[>] (1:ℝ), Orbit11Opt true a h (p a) ∧
          Orbit11Levels (p a) j 1 (n-j-1) (x a) (y a) (z a)) →
        Tendsto (fun a => (x a,y a,z a)) (𝓝[>] 1) (𝓝 (continuity18A j u,u,0)) := by
  have hn' : 1 < n := by omega
  have h0 : 0 < h := lt_of_le_of_lt
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ) ≤ j)) hh.1
  have h1 : h < log n := hh.2.trans_lt (Real.log_lt_log
    (by positivity) (by exact_mod_cast hn))
  constructor
  · filter_upwards [continuity18_min hn' ⟨h0,h1⟩,continuity18_band hj hn hh] with a ha ht
    exact ⟨ha.1,ha.2,ht⟩
  obtain ⟨u,⟨hu,he⟩,hx⟩ := continuity18_root hj hh
  exact ⟨u,⟨hu,he,fun _ _ _ _ ho => continuity18_limit hj hn hh hu he ho⟩,
    fun v hv => hx v ⟨hv.1,hv.2.1⟩⟩

end Selection
