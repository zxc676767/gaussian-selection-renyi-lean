import Quad10All
import Quad10Work01
import Quad10Work02
import Quad10Work03
import Quad10Work04
import Quad10Work05
import Quad10Work06
import Quad10Work07
import Quad10Work08
import Quad10Work09
import Quad10Work10
import Quad10Work11
import Quad10Work12
import Quad10Work13
import Quad10Work14
import Quad10Work15
import Quad10Work16
import Quad10Work17
import Quad10Work18
import Quad10Work19
import Quad10Work20
import Quad10Work21
import Quad10Work22
import Quad10Work23
import Quad10Work24
import Quad10Work25
import Quad10Work26
import Quad10Work27
import Quad10Work28
import Quad10Work29
import Quad10Work30
import Quad10Work31
import Quad10Work32
import Quad10Work33
import Quad10Work34
import Quad10Work35
import Quad10Work36
import Quad10Work37
import Quad10Work38
import Quad10Work39
import Quad10Work40

noncomputable section
namespace Selection
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad10_complete : Quad10Rest :=
  ⟨quad10_job001,
    quad10_job002,
    quad10_job003,
    quad10_job004,
    quad10_job005,
    quad10_job006,
    quad10_job007,
    quad10_job008,
    quad10_job009,
    quad10_job010,
    quad10_job011,
    quad10_job012,
    quad10_job013,
    quad10_job014,
    quad10_job015,
    quad10_job016,
    quad10_job017,
    quad10_job018,
    quad10_job019,
    quad10_job020,
    quad10_job021,
    quad10_job022,
    quad10_job023,
    quad10_job024,
    quad10_job025,
    quad10_job026,
    quad10_job027,
    quad10_job028,
    quad10_job029,
    quad10_job030,
    quad10_job031,
    quad10_job032,
    quad10_job033,
    quad10_job034,
    quad10_job035,
    quad10_job036,
    quad10_job037,
    quad10_job038,
    quad10_job039,
    quad10_job040,
    quad10_job041,
    quad10_job042,
    quad10_job043,
    quad10_job044,
    quad10_job045,
    quad10_job046,
    quad10_job047,
    quad10_job048,
    quad10_job049,
    quad10_job050,
    quad10_job051,
    quad10_job052,
    quad10_job053,
    quad10_job054,
    quad10_job055,
    quad10_job056,
    quad10_job057,
    quad10_job058,
    quad10_job059,
    quad10_job060,
    quad10_job061,
    quad10_job062,
    quad10_job063,
    quad10_job064,
    quad10_job065,
    quad10_job066,
    quad10_job067,
    quad10_job068,
    quad10_job069,
    quad10_job070,
    quad10_job071,
    quad10_job072,
    quad10_job073,
    quad10_job074,
    quad10_job075,
    quad10_job076,
    quad10_job077,
    quad10_job078,
    quad10_job079,
    quad10_job080,
    quad10_job081,
    quad10_job082,
    quad10_job083,
    quad10_job084,
    quad10_job085,
    quad10_job086,
    quad10_job087,
    quad10_job088,
    quad10_job089,
    quad10_job090,
    quad10_job091,
    quad10_job092,
    quad10_job093,
    quad10_job094,
    quad10_job095,
    quad10_job096,
    quad10_job097,
    quad10_job098,
    quad10_job099,
    quad10_job100,
    quad10_job101,
    quad10_job102,
    quad10_job103,
    quad10_job104,
    quad10_job105,
    quad10_job106,
    quad10_job107,
    quad10_job108,
    quad10_job109,
    quad10_job110,
    quad10_job111,
    quad10_job112,
    quad10_job113,
    quad10_job114,
    quad10_job115,
    quad10_job116,
    quad10_job117,
    quad10_job118,
    quad10_job119,
    quad10_job120,
    quad10_job121,
    quad10_job122,
    quad10_job123,
    quad10_job124,
    quad10_job125,
    quad10_job126,
    quad10_job127,
    quad10_job128,
    quad10_job129,
    quad10_job130,
    quad10_job131,
    quad10_job132,
    quad10_job133,
    quad10_job134,
    quad10_job135,
    quad10_job136,
    quad10_job137,
    quad10_job138,
    quad10_job139,
    quad10_job140,
    quad10_job141,
    quad10_job142,
    quad10_job143,
    quad10_job144,
    quad10_job145,
    quad10_job146,
    quad10_job147,
    quad10_job148,
    quad10_job149,
    quad10_job150,
    quad10_job151,
    quad10_job152,
    quad10_job153,
    quad10_job154,
    quad10_job155,
    quad10_job156,
    quad10_job157,
    quad10_job158,
    quad10_job159,
    quad10_job160⟩

theorem quad10_closed : Slide10Test := quad10_resolve quad10_complete

theorem gaussian_quad10_closed {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 :=
  gaussian_low10_three ha hp he quad10_closed hm

end Selection
