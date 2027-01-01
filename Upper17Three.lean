import Upper17Ties
import Fill15Paper

noncomputable section
open Real Set
namespace Selection
variable {α h : ℝ}

theorem upper17_no_flat (B : Orbit11Block 3 1 1 1) (ha : 1 < α)
    (hh : h ∈ Ioo 0 (log 3))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ∃ d, (t,d) ∈ upper17Sol B α h) : False := by
  obtain ⟨_,hl⟩ := hf 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨_,hr⟩ := hf 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨h₂,hL⟩ := upper17_left B ha hl
  have hR := upper17_right B ha hr
  have he : orbit11End3 α h = fill15Upper 3 α h := by
    rw [orbit11End3,if_neg (not_lt.mpr h₂.le),if_neg h₂.ne',hL,hR,min_self]
  obtain ⟨d,hd⟩ := hf (1/2) (by constructor <;> norm_num)
  have hp := upper17_solution B ha (show h ∈ Ioo (0:ℝ) (log (3:ℕ)) by simpa using hh)
    (by decide) hd
  have R : Orbit11Shape 1 1 1 (1/2) := ⟨by decide,by decide,by norm_num,by norm_num⟩
  obtain ⟨hz,hy,hx⟩ := R.ordered (show 0 < d from hd.1)
  have h3 : (positiveMasses (B.ray (1/2) d)).card = 3 :=
    (B.levels R.left R.right hz hy hx).three (by decide)
  have ht := gaussian15_three_strict ha hh hp.1 hp.2.1 (by rw [h3]; decide)
  exact ht.ne (he.trans hd.2.2.symm)

theorem upper17_three_finite (ha : 1 < α) (hh : h ∈ Ioo 0 (log (3:ℕ)))
    (hs : Upper17Rows 3 α h) :
    {p : Fin 3 → ℝ | Orbit11Opt true α h p}.Finite := by
  apply (upper17_rows_iff ha hh).mpr
  rintro ⟨k,l⟩ hr
  by_contra hi
  have hi' : (upper17Wins 3 α h (k,l)).Infinite := hi
  obtain ⟨_,hl,_⟩ := hi'.nonempty
  obtain ⟨B,hB⟩ := hs k l hr hl
  obtain ⟨_,rfl,rfl,_,hf⟩ := upper17_rigidity B ha hh hr hB hi'
  exact upper17_no_flat B ha (by simpa using hh) hf

end Selection