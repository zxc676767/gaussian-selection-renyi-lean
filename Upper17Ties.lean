import Upper17Law
import Upper17Rigidity

noncomputable section
open Real Set
namespace Selection

variable {α h : ℝ}

set_option maxHeartbeats 700000 in
theorem upper17_left (B : Orbit11Block 3 1 1 1) (ha : 1 < α)
    {d : ℝ} (hd : (0,d) ∈ upper17Sol B α h) :
    log 2 < h ∧ orbit11Track 2 0 1 α h (1/2) = fill15Upper 3 α h := by
  have R : Orbit11Shape 2 0 1 (1/2) := ⟨by decide,by decide,by norm_num,by norm_num⟩
  have hm : orbit11D 1 1 1 0 d = orbit11D 2 0 1 (1/2) d := by
    funext t
    simp only [orbit11D,Nat.cast_zero,zero_mul,one_mul,add_zero,pow_zero,pow_one]
    ring
  have hp : orbit11Power 2 0 1 α (1/2) d = orbit11Power 1 1 1 α 0 d := by
    simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,hm]
    ring
  have hs : Orbit11Scale 2 0 1 α h (1/2) d := ⟨hd.1,hp.trans hd.2.1⟩
  refine ⟨by simpa using (R.scale_range ha hs).1,?_⟩
  rw [orbit11Track,if_neg (by decide),orbit11_direct_scale R ha hs,orbit11_value R hd.1]
  have hw : gaussianWidth (B.ray 0 d) = fill15Upper 3 α h := hd.2.2
  rw [←hw,B.upper17_sum (by decide)]
  simp [orbit11Weight,hm]
  ring

set_option maxHeartbeats 700000 in
theorem upper17_right (B : Orbit11Block 3 1 1 1) (ha : 1 < α)
    {d : ℝ} (hd : (1,d) ∈ upper17Sol B α h) :
    orbit11Track 1 0 2 α h (1/2) = fill15Upper 3 α h := by
  have R : Orbit11Shape 1 0 2 (1/2) := ⟨by decide,by decide,by norm_num,by norm_num⟩
  have hm : orbit11D 1 1 1 1 d = orbit11D 1 0 2 (1/2) d := by
    funext t
    simp only [orbit11D,Nat.cast_zero,zero_mul,one_mul,add_zero,pow_zero,pow_one]
    ring
  have hp : orbit11Power 1 0 2 α (1/2) d = orbit11Power 1 1 1 α 1 d := by
    simp [orbit11Power,orbit11A,orbit11B,orbit11C,orbit11J,hm]
    ring
  have hs : Orbit11Scale 1 0 2 α h (1/2) d := ⟨hd.1,hp.trans hd.2.1⟩
  rw [orbit11Track,if_neg (by decide),orbit11_direct_scale R ha hs,orbit11_value R hd.1]
  have hw : gaussianWidth (B.ray 1 d) = fill15Upper 3 α h := hd.2.2
  rw [←hw,B.upper17_sum (by decide)]
  simp [orbit11Weight,hm]
  ring

end Selection