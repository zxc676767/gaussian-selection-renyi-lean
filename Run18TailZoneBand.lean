import Run18TailTieWindow
import Run18TailBranchInterval

/-! Throughout each predicted transition window the exact problem reduces to that adjacent pair. -/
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

theorem tailzone18_pair (hd : 0 < d) (hn : d < n) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ tailtie18Window d →
      tailbr18Pair n d (d+1) (1+u) h := by
  letI : NeZero n := ⟨(hd.trans hn).ne'⟩
  have h1 : tailtie18Mid (d-1) ∈ Ioo (rung18Next (d-1)) (rung18Next d) :=
    ⟨(tailtie18_mid _).1,(tailtie18_inside hd).1⟩
  have h2 : tailtie18Mid d ∈ Ioo (rung18Next (d+1-1)) (rung18Next (d+1)) :=
    ⟨(tailtie18_mid _).1,(tailtie18_mid _).2⟩
  obtain ⟨hp,hx,he⟩ := tailtie18_cell hd hn.le h1
  obtain ⟨_,hy,hf⟩ := tailtie18_cell (n:=n) (Nat.succ_pos d) hn h2
  have hu := tailbr18_interval hp (h1.2.trans h2.1).le hx hy he hf
  exact hu.mono fun _ hi h hh => hi h (Ioo_subset_Icc_self hh)

theorem tailzone18_all (n : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → d < n → ∀ h,
      centerlaw18M u h ∈ tailtie18Window d → tailbr18Pair n d (d+1) (1+u) h := by
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ j : Fin n, 0 < j.val → ∀ h,
      centerlaw18M u h ∈ tailtie18Window j.val → tailbr18Pair n j.val (j.val+1) (1+u) h := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 0 < j.val
    · exact (tailzone18_pair hj j.isLt).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hj h).elim
  exact hs.mono fun _ hi d hd hn => hi ⟨d,hn⟩ hd

end Selection
