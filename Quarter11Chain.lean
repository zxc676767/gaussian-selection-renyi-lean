import Quarter11Test

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {d : ℕ → Step11Data} {x y ρ : ℤ} {b : ℕ} {l : List (ℕ × ℕ)} {m Q : ℝ}

theorem quarter11_pos (h : 0 < b) : 0 < slide11Value b := by
  unfold slide11Value
  positivity

theorem quarter11_end (hc : (100000000000000000000:ℤ) < (b : ℤ) * (250000 * b - 1000000 * ρ)) :
    1 < slide11Value b * (250000/1000000 * slide11Value b-slide11Value ρ) := by
  have he : (100000000000000000000:ℝ) < (b : ℝ) * (250000 * b - 1000000 * (ρ:ℝ)) := by
    exact_mod_cast hc
  unfold slide11Value
  push_cast
  linarith only [he]

theorem quarter11_chain (hd : Quarter11Data (slide11At y) d)
    (hy : |slide11Value y| ≤ 3) (hg : Quarter11Dom (slide11Value y) m Q) (hb : 0 < b)
    (hm : slide11Value b ≤ m) (hc : quarter11Chain d y ρ b l = true) :
    quarter11Target (slide11Value ρ) m < Q := by
  induction l generalizing b with
  | nil =>
    rw [quarter11Chain] at hc
    exact quarter11_after (quarter11_pos hb) hm hg.1 (quarter11_end (of_decide_eq_true hc))
  | cons p l ih =>
    obtain ⟨k,t⟩ := p
    simp only [quarter11Chain,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hk,hb'⟩,h₁⟩,h₂⟩,h₃⟩ := hc
    rcases le_total m (slide11Value t) with hl|hl
    · have hz : 0 ≤ zoneCutU ((some k).map zoneZ) (slide11Value y) := (millsL_pos _).le
      exact quarter11_get hz hg (quarter11_between hm hl
        (quarter11_sign hd hy (a := some k) (Nat.le_of_lt hk) h₁)
        (quarter11_sign hd hy (a := some k) (Nat.le_of_lt hk) h₂))
    exact ih (hb.trans_le hb') hl h₃

def Quarter11Step (x y : ℤ) : Prop :=
  -3 ≤ slide11Value x ∧ ∃ ρ : ℝ, -0.083 * slide11Value x ≤ ρ * (1 - 0.083 * (slide11Value x)^2/2) ∧
    ∀ m Q, 0 < m → Quarter11Dom (slide11Value y) m Q → quarter11Target ρ m < Q

theorem quarter11_bound (h : -166 * 10000000 * 10000000 * x ≤ ρ * (2000 * 10000000^2 - 83*x^2)) :
    -0.083 * slide11Value x ≤ slide11Value ρ * (1 - 0.083 * (slide11Value x)^2/2) := by
  have hc : -166 * 10000000 * 10000000 * (x:ℝ) ≤ (ρ:ℝ) * (2000 * 10000000^2 - 83*(x:ℝ)^2) := by
    exact_mod_cast h
  unfold slide11Value
  linarith only [hc]

theorem quarter11_interval (hd : Quarter11Data (slide11At y) d)
    (ht : quarter11OK d x y ρ b l = true) : Quarter11Step x y := by
  simp only [quarter11OK,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hx,hxy,hy,hρ,hb⟩,h₁⟩,h₂⟩ := ht
  have hy' : |slide11Value y| ≤ 3 := by
    have h : (-30000000:ℝ) ≤ y := by exact_mod_cast hx.trans hxy.le
    have h' : (y:ℝ) ≤ 30000000 := by exact_mod_cast hy
    unfold slide11Value
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hx₁ : (-30000000:ℝ) ≤ x := by exact_mod_cast hx
  refine ⟨by unfold slide11Value; linarith only [hx₁],_,quarter11_bound hρ,?_⟩
  intro m Q hm hg
  rcases le_total m (slide11Value b) with hl|hl
  · exact quarter11_get le_rfl hg (quarter11_down hm hl (quarter11_sign hd hy' (a := none)
      (by decide) h₁))
  exact quarter11_chain hd hy' hg hb hl h₂

end Selection
