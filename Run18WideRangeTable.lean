import Run18WideRangeRow

/-! Finite ranges include the full-dimensional reduction, exact ties, a common error tolerance and the exclusion of reversals with small landing support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widerange18Table (d : ℕ) (u : ℝ) : Prop :=
  0 < u ∧ 0 < ratescale18R u ∧
  (∀ r ≤ d, widerange18Row r u (1/((d:ℝ)+1))) ∧
  (∀ n : ℕ, ∀ h > (0:ℝ), 2 ∈ trsupp18Sizes n u h ↔ 1 ≤ n ∧
    h ≤ if n = 1 then log 2 else rateuniversal18H 0 u) ∧
  (∀ h > (0:ℝ), centerlaw18M u h ≤ rung18Next (d+1) →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n →
      tinytable18Law n (min n (d+1)) u h ∧ ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ d+2) ∧
  (∀ l : ℕ, 0 < l → l ≤ d+3 → ordouter18Law l 1 u (ratewindow18H l u)) ∧
  ∀ (n : ℕ) (x y : ℝ), 0 < x → x < y →
    ∀ j ∈ trsupp18Sizes n u x, ∀ k ∈ trsupp18Sizes n u y, k < j →
      d+2 < k ∧ rung18Next (d+1) < centerlaw18M u x ∧ centerlaw18M u x < centerlaw18M u y

theorem widerange18_table (d : ℕ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), widerange18Table d u := by
  have hw : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i : Fin (d+1),
      widerange18Row i.val u (1/((d:ℝ)+1)) :=
    eventually_all.mpr fun i => widerange18_row i.val (by positivity)
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [self_mem_nhdsWithin,ratescale18_pos hb,hw,widerank18_binary,
    wideall18_result d,tinytable18_finite (d+3),wideescape18_mass d]
    with u hu hr hi hc ht hl he
  exact ⟨hu,hr,fun r h => hi ⟨r,Nat.lt_succ_of_le h⟩,hc,ht,hl,he⟩

end Selection
