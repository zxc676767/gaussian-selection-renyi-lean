import Run18TailBranchCross
import Run18TailBranchInterval

/-! Every compact bracket with successive endpoint decisions contains an actual tie of the two minimizing supports. -/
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

theorem tailbr18_result [NeZero n] (hp : 0 < x) (hs : x < y)
    (hx : tailflat18Off n x) (hy : tailflat18Off n y)
    (hd : rung18Index n x = d) (hl : rung18Index n y = d+1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ h ∈ Ioo (0:ℝ) (log 2),
      centerlaw18M u h ∈ Ioo x y ∧ tailbr18Tie n d (d+1) (1+u) h := by
  have h1 : 0 < d := hd ▸ (rung18_first (NeZero.pos n) hp).1.1
  have h2 : d+1 ≤ n := hl ▸ (rung18_first (NeZero.pos n) (hp.trans hs)).1.2
  filter_upwards [tailbr18_bounds hp hs hx hy hd hl,
    tailbr18_interval hp hs.le hx hy hd hl] with u hu hi
  obtain ⟨ha,hm,he,hf,hx',hxy,hy',ht,hw⟩ := hu
  have hz : ∀ h ∈ Icc (centerlaw18H u x) (centerlaw18H u y),
      tailbr18Pair n d (d+1) (1+u) h := fun h hh => hi h
    ⟨he.symm.trans_le (hm.monotone hh.1),(hm.monotone hh.2).trans_eq hf⟩
  obtain ⟨h,hg,hc⟩ := tailbr18_cross h1 (by omega) (Nat.succ_pos d) h2
    (by omega) ha hx' hxy hy' ht hw hz
  exact ⟨h,⟨hx'.trans hg.1,hg.2.trans hy'⟩,
    ⟨he.symm.trans_lt (hm hg.1),(hm hg.2).trans_eq hf⟩,hc⟩

end Selection
