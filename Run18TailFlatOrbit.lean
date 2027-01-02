import Full18Shape
import Run18TailAnswerBase

/-! An admissible pair of positive multiplicities determines both masses up to permutation. -/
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

theorem tailflat18_orbit (ha : 1 < a) (hl : 0 < l)
    (hp : Law p) (he : entropy a p = h) (ht : TwoPattern p 1 l)
    (hq : Law q) (hf : entropy a q = h) (hs : TwoPattern q 1 l) :
    ∃ σ : Equiv.Perm (Fin (n+1)), p = q ∘ σ := by
  obtain ⟨x,y,hxy⟩ := ht
  obtain ⟨v,w,hvw⟩ := hs
  obtain ⟨z,hz,hx,hy⟩ := hxy.root Nat.one_pos hl ha hp he
  obtain ⟨hv,hw⟩ := hz.identify Nat.one_pos hl ha hvw hq hf
  rw [hx,hy] at hxy
  rw [hv,hw] at hvw
  exact hvw.permutation hxy

def tailflat18Class (n : ℕ) (a h : ℝ) (l : ℕ) : Prop :=
  (∀ p : Fin (n+1) → ℝ, Orbit11Opt false a h p ↔
      Law p ∧ entropy a p = h ∧ TwoPattern p 1 l) ∧
  ∃ p : Fin (n+1) → ℝ, Orbit11Opt false a h p ∧
    ∀ q : Fin (n+1) → ℝ, Orbit11Opt false a h q ↔
      ∃ σ : Equiv.Perm (Fin (n+1)), q = p ∘ σ

theorem tailflat18_class [NeZero n] (ha : 1 < 1+u) (hh : h ∈ Ioo 0 (log 2))
    (hl : 0 < l) (ht : ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p →
      TwoPattern p 1 l) : tailflat18Class n (1+u) h l := by
  obtain ⟨p,j,hp⟩ := tailans18_select (n:=n) false u h
  have ho := (hp ⟨hh,ha⟩).1
  have he (q : Fin (n+1) → ℝ) (hq : Law q) (hf : entropy (1+u) q = h)
      (hs : TwoPattern q 1 l) := tailflat18_orbit ha hl hq hf hs ho.1 ho.2.1 (ht p ho)
  refine ⟨fun q => ⟨fun hq => ⟨hq.1,hq.2.1,ht q hq⟩,?_⟩,p,ho,fun q =>
    ⟨fun hq => he q hq.1 hq.2.1 (ht q hq),?_⟩⟩
  · rintro ⟨hq,hf,hs⟩
    obtain ⟨σ,rfl⟩ := he q hq hf hs
    exact full18_permute ho σ
  rintro ⟨σ,rfl⟩
  exact full18_permute ho σ

end Selection
