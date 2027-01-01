import Ties15Hessian

noncomputable section
namespace Selection

variable {U : Set Space15} {f g : Space15 → ℂ}

theorem Regular15.add (hf : Regular15 U f) (hg : Regular15 U g) :
    Regular15 U (fun p => f p + g p) :=
  ⟨hf.cont.add hg.cont,fun v p => (hf.lines v p).add (hg.lines v p)⟩

theorem Regular15.neg (hf : Regular15 U f) : Regular15 U (fun p => -f p) :=
  ⟨hf.cont.neg,fun v p => (hf.lines v p).neg⟩

theorem Regular15.pow (hf : Regular15 U f) (n : ℕ) : Regular15 U (fun p => f p ^ n) :=
  ⟨hf.cont.pow n,fun v p => (hf.lines v p).pow n⟩

theorem regular15_const (c : ℂ) (U : Set Space15) : Regular15 U (fun _ => c) :=
  ⟨continuousOn_const,fun _ _ => differentiableOn_const _⟩

structure Entries15 (U : Set Space15) (a : Space15 → Disk12Data) : Prop where
  u : ∀ i, Regular15 U (fun p => (a p).u i)
  g : ∀ i, Regular15 U (fun p => (a p).g i)
  d : ∀ i, Regular15 U (fun p => (a p).d i)

variable {a : Space15 → Disk12Data}

theorem Entries15.numerator (h : Entries15 U a) : Regular15 U (ties15N a) := by
  have x := regular15_form ties15X U
  have y := regular15_form ties15Y U
  have z := x.add y
  have w := (x.mul y).mul z
  have B := (((h.u 0).sub (h.u 1)).mul y).mul z
  have C := ((y.mul (h.u 0)).sub (z.mul (h.u 1))).add (x.mul (h.u 2))
  have term (i : Fin 3) {l m : Space15 → ℂ} (hl : Regular15 U l) (hm : Regular15 U m) :
      Regular15 U (fun p => disk12HT p.1 p.2 (a p) (l p) (m p) i) :=
    (hm.pow 2).mul (((h.g i).mul (B.add (C.mul hl))).sub (w.mul (h.d i)))
  exact ((term 0 x y).add (term 1 x.neg z.neg)).add
    (term 2 (((regular15_const 2 U).mul y).add x).neg x)

end Selection
