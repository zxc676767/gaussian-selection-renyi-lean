import Run18TailBranchAt
import Run18TailBranchPair

/-! A compact interval straddling a single lower step leaves just two candidate profiles, even at the endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailbr18_interval [NeZero n] (hp : 0 < x) (hs : x ≤ y)
    (hx : tailflat18Off n x) (hy : tailflat18Off n y)
    (hd : rung18Index n x = d) (hl : rung18Index n y = d+1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ Icc x y →
      tailbr18Pair n d (d+1) (1+u) h := by
  filter_upwards [tailreg18_band hp hs hx hy] with u hu
  intro h hh p ho
  obtain ⟨j,⟨hj,hk⟩,ht⟩ := hu h hh p ho
  rcases (show j = d ∨ j = d+1 by omega) with he|he
  · exact Or.inl (he ▸ ht)
  exact Or.inr (he ▸ ht)

theorem tailbr18_bounds [NeZero n] (hp : 0 < x) (hs : x < y)
    (hx : tailflat18Off n x) (hy : tailflat18Off n y)
    (hd : rung18Index n x = d) (hl : rung18Index n y = d+1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      1 < 1+u ∧ StrictMono (centerlaw18M u) ∧
      centerlaw18M u (centerlaw18H u x) = x ∧ centerlaw18M u (centerlaw18H u y) = y ∧
      0 < centerlaw18H u x ∧ centerlaw18H u x < centerlaw18H u y ∧
      centerlaw18H u y < log 2 ∧
      tailflat18Class n (1+u) (centerlaw18H u x) d ∧
      tailflat18Class n (1+u) (centerlaw18H u y) (d+1) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
    tailbr18_at hp hx hb,tailbr18_at (hp.trans hs) hy hb] with u hu hu' h1 h2
  have hm := centerlaw18_mono hu hu'
  have ht := hm.lt_iff_lt.mp (h1.1.trans_lt (hs.trans_eq h2.1.symm))
  exact ⟨lt_add_of_pos_right _ hu,hm,h1.1,h2.1,h1.2.1.1,ht,h2.2.1.2,
    hd ▸ h1.2.2,hl ▸ h2.2.2⟩

end Selection
