import Run18TailTieCells
import Run18TailBranchResult

/-! Every adjacent pair actually wins together between the two neighboring open cells. -/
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

theorem tailtie18_bracket (hd : 0 < d) (hn : d < n)
    (hx : x ∈ Ioo (rung18Next (d-1)) (rung18Next d))
    (hy : y ∈ Ioo (rung18Next d) (rung18Next (d+1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ h ∈ Ioo (0:ℝ) (log 2),
      centerlaw18M u h ∈ Ioo x y ∧ tailbr18Tie n d (d+1) (1+u) h := by
  letI : NeZero n := ⟨(hd.trans hn).ne'⟩
  obtain ⟨hp,ha,he⟩ := tailtie18_cell hd hn.le hx
  obtain ⟨_,hb,hf⟩ := tailtie18_cell (n:=n) (Nat.succ_pos d) hn hy
  exact tailbr18_result hp (hx.2.trans hy.1) ha hb he hf

theorem tailtie18_close (hd : 0 < d) (hn : d < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ h ∈ Ioo (0:ℝ) (log 2),
      |centerlaw18M u h - rung18Next d| < ε ∧ tailbr18Tie n d (d+1) (1+u) h := by
  have hl := tailtie18_lt (show d-1 < d by omega)
  have hr := tailtie18_lt (Nat.lt_succ_self d)
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hl (sub_lt_self (rung18Next d) he))
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hr (lt_add_of_pos_right (rung18Next d) he))
  have h1 := max_lt_iff.mp hx
  have h2 := lt_min_iff.mp hy'
  filter_upwards [tailtie18_bracket hd hn ⟨h1.1,hx'⟩ ⟨hy,h2.1⟩] with u hu
  obtain ⟨h,hh,hm,ht⟩ := hu
  exact ⟨h,hh,abs_lt.mpr ⟨by linarith only [h1.2,hm.1],by linarith only [h2.2,hm.2]⟩,ht⟩

end Selection
