import Run18TinyLiftValid

/-! Transport the exact minimum and both orbit types from a smaller dimension under a bound on all winning supports. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinylift18_result [NeZero n] {d : ℕ} {z : ℕ × ℕ}
    (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) (hd : d ≤ n)
    (hv : tailzone18Valid d (1+u) h z)
    (hb : ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p →
      (positiveSupport p).card ≤ d+1) :
    orbit11Answer false (d+1) (1+u) h = orbit11Answer false (n+1) (1+u) h ∧
    trsupp18Sizes d u h = trsupp18Sizes n u h ∧ tailzone18Valid n (1+u) h z := by
  obtain ⟨p,_,hp⟩ := tailans18_select (n:=n) false u h
  have ho := (hp ⟨hh,lt_add_of_pos_right _ hu⟩).1
  have he := (ratetransfer18_down hu hd (hb p ho) ⟨p,ho,rfl⟩).2
  have hs : trsupp18Sizes d u h = trsupp18Sizes n u h := by
    rw [ratetransfer18_eq hu hd he]
    apply Set.inter_eq_self_of_subset_left
    rintro k ⟨q,hq,rfl⟩
    exact hb q hq
  exact ⟨he,hs,tinylift18_valid hu hh hd hv hs⟩

end Selection
