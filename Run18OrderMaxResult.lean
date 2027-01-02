import Run18OrderMaxTransport
import Run18OrderMaxOptions

/-! Moving to any strictly higher order along an equal-tail maximizer leaves exactly its permutation orbit, even if it had been tied at the original order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordmax18_higher [NeZero n] (ha : 1 < a) (hu : a < u) (H : TwoPattern p 1 n)
    (hp : Orbit11Opt true a (entropy a p) p) :
    ∀ q, Orbit11Opt true u (entropy u p) q ↔
      ∃ σ : Equiv.Perm (Fin (n+1)), q = p ∘ σ := by
  have hs := ha.trans hu
  have hh := show entropy u p ∈ Icc 0 (log ↑(n+1 : ℕ)) from
    ⟨entropy_nonneg hp.1 hs,entropy_le_log hp.1 hs⟩
  obtain ⟨r,hr⟩ := orbit12_achieved true hs hh
  have hk := ordmax18_transport ha hu H hp hr
  obtain ⟨τ,he⟩ := tailflat18_orbit hs (NeZero.pos n) hp.1 rfl H hr.1 hr.2.1 hk
  have ht : Orbit11Opt true u (entropy u p) p := by
    have hw := ordmax18_perm hr τ
    rwa [← he] at hw
  intro q
  constructor
  · intro hq
    exact tailflat18_orbit hs (NeZero.pos n) hq.1 hq.2.1
      (ordmax18_transport ha hu H hp hq) hp.1 rfl H
  rintro ⟨σ,rfl⟩
  exact ordmax18_perm ht σ

theorem ordmax18_exclude {c : ℕ} {q : Fin (c+1+1) → ℝ}
    (hc : 1 ≤ c) (ha : 1 < a) (hu : a < u) (hh : h ∈ Ioc 0 (log 2))
    (hq : Orbit11Opt true a h q)
    (ht : ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true u (entropy u q) p → tailsplit18Shape p) :
    tailsplit18Shape q := by
  rcases ordmax18_options hc ha hh hq with H|H
  · have ho : Orbit11Opt true a (entropy a q) q := by rwa [hq.2.1]
    have hn := (ordmax18_higher ha hu H ho q).mpr ⟨Equiv.refl _,rfl⟩
    exact (ordmax18_not (ht q hn) H).elim
  exact H

end Selection
