import Run18OrderCountEvents
import Run18TraceSupportResult

/-! Each cut carries exactly two consecutive positive support sizes. This identifies the cut by those sizes alone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordcount18_rank {H : Fin (n-1) → ℝ} (hs : StrictMono H)
    (i : Fin (n-1)) (hp : trstair18Profile n u (H i) H) :
    trsupp18Sizes n u (H i) = {i.val+2,i.val+3} := by
  rw [trsupp18_sizes hp.1,trrank18_tie hs i]
  dsimp only
  rw [show 1+(i.val+1) = i.val+2 by omega,show 1+(i.val+1+1) = i.val+3 by omega]

theorem ordcount18_identify {H : Fin (n-1) → ℝ} (hs : StrictMono H)
    (i : Fin (n-1)) (hp : trstair18Profile n u h H)
    (hl : i.val+2 ∈ trsupp18Sizes n u h) (hr : i.val+3 ∈ trsupp18Sizes n u h) :
    h = H i := by
  have ht : trint18Tie n u h := by
    obtain ⟨p,hp',h1⟩ := hl
    obtain ⟨q,hq',h2⟩ := hr
    exact ⟨p,q,hp',hq',by omega⟩
  obtain ⟨j,hj⟩ := (trstair18_iff hs h).mp ((trint18_tie hp.1).mp ht)
  subst h
  rw [ordcount18_rank hs j hp] at hl hr
  change i.val+2 = j.val+2 ∨ i.val+2 = j.val+3 at hl
  change i.val+3 = j.val+2 ∨ i.val+3 = j.val+3 at hr
  exact congrArg H (Fin.ext (by omega))

end Selection
