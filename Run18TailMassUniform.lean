import Run18TailMassWindow

/-! Uniformity in all feasible laws, with variable dimension and
no optimality or strict positivity assumptions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {N : ι → ℕ}

theorem tailmass18_envelope (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hl : Tendsto (fun i => b i*log (N i)) F (𝓝 0)) :
    ∀ᶠ i in F, ∀ (p : Fin (N i) → ℝ) (j : Fin (N i)), Law p → entropy (1+b i) p = f i →
      (∀ k, p k ≤ p j) →
      tailmass18Floor (N i) (b i) (f i) (centerlaw18R (b i)) ≤ (1-p j)/centerlaw18R (b i) ∧
        (1-p j)/centerlaw18R (b i) ≤ tailmass18Hi (b i) (f i) (centerlaw18R (b i)) := by
  have hd : Tendsto (fun i => 1+b i-(centerlaw18R (b i)/N i)^b i) F (𝓝 centerlaw18L) := by
    have h0 := (tendsto_nhdsWithin_iff.mp hb).1
    simpa only [add_zero,centerlaw18L] using (h0.const_add 1).sub (tailmass18_radius hb hn hl)
  have hh : Tendsto (fun i => 1-f i ^ b i) F (𝓝 centerlaw18L) :=
    (centerlaw18_power_h hp hb hm).const_sub 1
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hd.eventually (lt_mem_nhds centerlaw18_pos),
    hh.eventually (lt_mem_nhds centerlaw18_pos)] with i hi hdi hhi
  intro p j hu he hj
  exact ⟨tailmass18_floor hu hi he j (centerlaw18_radius _) hdi,
    tailmass18_right hu hi he hj (centerlaw18_radius _) hhi⟩

theorem tailmass18_uniform (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hl : Tendsto (fun i => b i*log (N i)) F (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ (p : Fin (N i) → ℝ) (j : Fin (N i)), Law p → entropy (1+b i) p = f i →
      (∀ k, p k ≤ p j) → |(1-p j)/centerlaw18R (b i)-m| < ε := by
  filter_upwards [tailmass18_envelope hp hb hm hn hl,
    (tailmass18_floor_limit hb hm hn hl).eventually (lt_mem_nhds (sub_lt_self m hε)),
    (tailmass18_ceiling hp hb hm).eventually (gt_mem_nhds (lt_add_of_pos_right m hε))]
    with i hi h1 h2
  intro p j hu he hj
  obtain ⟨hs,ht⟩ := hi p j hu he hj
  have hh : m-ε < (1-p j)/centerlaw18R (b i) := lt_of_lt_of_le h1 hs
  have hk : (1-p j)/centerlaw18R (b i) < m+ε := lt_of_le_of_lt ht h2
  rw [abs_lt]
  constructor <;> linarith only [hh,hk]

end Selection
