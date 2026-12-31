import Slide11Test

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {d : ℕ → Step11Data} {x y ρ : ℤ} {b : ℕ} {l : List (ℕ × ℕ)} {m Q : ℝ}

theorem slide11_pos (h : 0 < b) : 0 < slide11Value b := by
  unfold slide11Value
  positivity

theorem slide11_end (hc : (100000000000000000000:ℤ) < (b : ℤ) * (230000 * b - 1000000 * ρ)) :
    1 < slide11Value b * (230000/1000000 * slide11Value b-slide11Value ρ) := by
  have he : (100000000000000000000:ℝ) < (b : ℝ) * (230000 * b - 1000000 * (ρ:ℝ)) := by
    exact_mod_cast hc
  unfold slide11Value
  push_cast
  linarith only [he]

theorem slide11_chain (hw : Cert8WeightSpec slide11W) (hd : Slide11Data (slide11At y) d)
    (hy : |slide11Value y| ≤ 3) (hg : Slide11Dom (slide11Value y) m Q) (hb : 0 < b)
    (hm : slide11Value b ≤ m) (hc : slide11FineChain d y ρ b l = true) :
    slide11Target (slide11Value ρ) m < Q := by
  induction l generalizing b with
  | nil =>
    rw [slide11FineChain] at hc
    exact slide11_after (slide11_pos hb) hm hg.1 (slide11_end (of_decide_eq_true hc))
  | cons p l ih =>
    obtain ⟨k,t⟩ := p
    simp only [slide11FineChain,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hk,hb'⟩,h₁⟩,h₂⟩,h₃⟩ := hc
    rcases le_total m (slide11Value t) with hl|hl
    · have hz : 0 ≤ zoneCutU ((some k).map zoneZ) (slide11Value y) := (millsL_pos _).le
      exact slide11_get hz hg (slide11_between hm hl
        (slide11_sign hw hd hy (a := some k) (Nat.le_of_lt hk) h₁)
        (slide11_sign hw hd hy (a := some k) (Nat.le_of_lt hk) h₂))
    exact ih (hb.trans_le hb') hl h₃

def Slide11Step (x y : ℤ) : Prop :=
  -3 ≤ slide11Value x ∧ ∃ ρ : ℝ, -0.091 * slide11Value x ≤ ρ * (1 - 0.091 * (slide11Value x)^2/2) ∧
    ∀ m Q, 0 < m → Slide11Dom (slide11Value y) m Q → slide11Target ρ m < Q

theorem slide11_bound (h : -182 * 10000000 * 10000000 * x ≤ ρ * (2000 * 10000000^2 - 91*x^2)) :
    -0.091 * slide11Value x ≤ slide11Value ρ * (1 - 0.091 * (slide11Value x)^2/2) := by
  have hc : -182 * 10000000 * 10000000 * (x:ℝ) ≤ (ρ:ℝ) * (2000 * 10000000^2 - 91*(x:ℝ)^2) := by
    exact_mod_cast h
  unfold slide11Value
  linarith only [hc]

theorem slide11_interval (hw : Cert8WeightSpec slide11W) (hd : Slide11Data (slide11At y) d)
    (ht : slide11FineOK d x y ρ b l = true) : Slide11Step x y := by
  simp only [slide11FineOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hx,hxy,hy,hρ,hb⟩,h₁⟩,h₂⟩ := ht
  have hy' : |slide11Value y| ≤ 3 := by
    have h : (-30000000:ℝ) ≤ y := by exact_mod_cast hx.trans hxy.le
    have h' : (y:ℝ) ≤ 30000000 := by exact_mod_cast hy
    unfold slide11Value
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hx₁ : (-30000000:ℝ) ≤ x := by exact_mod_cast hx
  refine ⟨by unfold slide11Value; linarith only [hx₁],_,slide11_bound hρ,?_⟩
  intro m Q hm hg
  rcases le_total m (slide11Value b) with hl|hl
  · exact slide11_get le_rfl hg (slide11_down hm hl (slide11_sign hw hd hy' (a := none)
      (by decide) h₁))
  exact slide11_chain hw hd hy' hg hb hl h₂

end Selection
