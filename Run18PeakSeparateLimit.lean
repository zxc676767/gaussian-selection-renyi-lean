import Run18PeakSeparateExclude

/-! Any limit of rescaled followers of genuine split maximizers has its maximum at the larger quadratic root, even at the limiting transition. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {P : ι → Fin (c+1+1) → ℝ} {I J : ι → Fin (c+1+1)}

theorem peaksep18_limit [F.NeBot] (hc : 1 ≤ c) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, peaksep18Data (P i) (b i) (f i) (I i) (J i))
    {v : Fin (c+1) → ℝ} (hw : v ∈ limitpeak18Maxima c m)
    (hy : Tendsto (fun i => tailwidth18Y (P i) (I i) (b i)) F (𝓝 v)) :
    Tendsto (fun i => P i (J i) / centerlaw18R (b i)) F (𝓝 (splitgain18Big c m)) := by
  have h1 : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hs := hv.mono fun _ H => H.2.2
  rcases (limitpeak18_iff hc hp).mp hw with ⟨hl,rfl⟩|⟨hl,j,rfl⟩
  · have ht : Tendsto (fun i => P i (J i) / centerlaw18R (b i)) F (𝓝 (m/((c:ℝ)+1))) :=
      peaksep18_max 0 (fun _ => le_rfl) hs hy
    by_cases h : m < (c:ℝ)+1
    · exact (peaksep18_exclude hc hp hb hm hv
        ⟨by positivity,(div_lt_one (by positivity)).mpr h⟩ ht).elim
    rcases h1.eq_or_lt with he|he
    · rw [← he,splitgain18_two] at hl
      rw [← he] at h ht ⊢
      have hm' : m = 2 := by linarith only [hl,h]
      rw [hm'] at ht ⊢
      norm_num [splitgain18Big] at ht ⊢
      exact ht
    exact (h (hl.trans_lt (splitgain18_location he).2)).elim
  have hu := (splitgain18_sqrt h1).trans
    (splitgain18_big h1 ((splitgain18_admissible h1).trans hl)).1
  have hg : ∀ l, limitpeak18Split (splitgain18Big c m) j l ≤ splitgain18Big c m := by
    intro l
    rw [limitpeak18Split]
    split
    · exact le_rfl
    exact (one_div_le_one_div_of_le zero_lt_one hu).trans (by simpa using hu)
  have hh : limitpeak18Split (splitgain18Big c m) j j = splitgain18Big c m := if_pos rfl
  have ht := peaksep18_max j (fun l => (hg l).trans_eq hh.symm) hs hy
  rwa [hh] at ht

end Selection
