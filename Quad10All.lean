import Quad10Maps
import Quad10Pilot

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096

def Quad10Rest : Prop :=
  Quad10Job001 ∧
  Quad10Job002 ∧
  Quad10Job003 ∧
  Quad10Job004 ∧
  Quad10Job005 ∧
  Quad10Job006 ∧
  Quad10Job007 ∧
  Quad10Job008 ∧
  Quad10Job009 ∧
  Quad10Job010 ∧
  Quad10Job011 ∧
  Quad10Job012 ∧
  Quad10Job013 ∧
  Quad10Job014 ∧
  Quad10Job015 ∧
  Quad10Job016 ∧
  Quad10Job017 ∧
  Quad10Job018 ∧
  Quad10Job019 ∧
  Quad10Job020 ∧
  Quad10Job021 ∧
  Quad10Job022 ∧
  Quad10Job023 ∧
  Quad10Job024 ∧
  Quad10Job025 ∧
  Quad10Job026 ∧
  Quad10Job027 ∧
  Quad10Job028 ∧
  Quad10Job029 ∧
  Quad10Job030 ∧
  Quad10Job031 ∧
  Quad10Job032 ∧
  Quad10Job033 ∧
  Quad10Job034 ∧
  Quad10Job035 ∧
  Quad10Job036 ∧
  Quad10Job037 ∧
  Quad10Job038 ∧
  Quad10Job039 ∧
  Quad10Job040 ∧
  Quad10Job041 ∧
  Quad10Job042 ∧
  Quad10Job043 ∧
  Quad10Job044 ∧
  Quad10Job045 ∧
  Quad10Job046 ∧
  Quad10Job047 ∧
  Quad10Job048 ∧
  Quad10Job049 ∧
  Quad10Job050 ∧
  Quad10Job051 ∧
  Quad10Job052 ∧
  Quad10Job053 ∧
  Quad10Job054 ∧
  Quad10Job055 ∧
  Quad10Job056 ∧
  Quad10Job057 ∧
  Quad10Job058 ∧
  Quad10Job059 ∧
  Quad10Job060 ∧
  Quad10Job061 ∧
  Quad10Job062 ∧
  Quad10Job063 ∧
  Quad10Job064 ∧
  Quad10Job065 ∧
  Quad10Job066 ∧
  Quad10Job067 ∧
  Quad10Job068 ∧
  Quad10Job069 ∧
  Quad10Job070 ∧
  Quad10Job071 ∧
  Quad10Job072 ∧
  Quad10Job073 ∧
  Quad10Job074 ∧
  Quad10Job075 ∧
  Quad10Job076 ∧
  Quad10Job077 ∧
  Quad10Job078 ∧
  Quad10Job079 ∧
  Quad10Job080 ∧
  Quad10Job081 ∧
  Quad10Job082 ∧
  Quad10Job083 ∧
  Quad10Job084 ∧
  Quad10Job085 ∧
  Quad10Job086 ∧
  Quad10Job087 ∧
  Quad10Job088 ∧
  Quad10Job089 ∧
  Quad10Job090 ∧
  Quad10Job091 ∧
  Quad10Job092 ∧
  Quad10Job093 ∧
  Quad10Job094 ∧
  Quad10Job095 ∧
  Quad10Job096 ∧
  Quad10Job097 ∧
  Quad10Job098 ∧
  Quad10Job099 ∧
  Quad10Job100 ∧
  Quad10Job101 ∧
  Quad10Job102 ∧
  Quad10Job103 ∧
  Quad10Job104 ∧
  Quad10Job105 ∧
  Quad10Job106 ∧
  Quad10Job107 ∧
  Quad10Job108 ∧
  Quad10Job109 ∧
  Quad10Job110 ∧
  Quad10Job111 ∧
  Quad10Job112 ∧
  Quad10Job113 ∧
  Quad10Job114 ∧
  Quad10Job115 ∧
  Quad10Job116 ∧
  Quad10Job117 ∧
  Quad10Job118 ∧
  Quad10Job119 ∧
  Quad10Job120 ∧
  Quad10Job121 ∧
  Quad10Job122 ∧
  Quad10Job123 ∧
  Quad10Job124 ∧
  Quad10Job125 ∧
  Quad10Job126 ∧
  Quad10Job127 ∧
  Quad10Job128 ∧
  Quad10Job129 ∧
  Quad10Job130 ∧
  Quad10Job131 ∧
  Quad10Job132 ∧
  Quad10Job133 ∧
  Quad10Job134 ∧
  Quad10Job135 ∧
  Quad10Job136 ∧
  Quad10Job137 ∧
  Quad10Job138 ∧
  Quad10Job139 ∧
  Quad10Job140 ∧
  Quad10Job141 ∧
  Quad10Job142 ∧
  Quad10Job143 ∧
  Quad10Job144 ∧
  Quad10Job145 ∧
  Quad10Job146 ∧
  Quad10Job147 ∧
  Quad10Job148 ∧
  Quad10Job149 ∧
  Quad10Job150 ∧
  Quad10Job151 ∧
  Quad10Job152 ∧
  Quad10Job153 ∧
  Quad10Job154 ∧
  Quad10Job155 ∧
  Quad10Job156 ∧
  Quad10Job157 ∧
  Quad10Job158 ∧
  Quad10Job159 ∧
  Quad10Job160

theorem quad10_integrals (hs : Quad10Rest) : Arc10Integrals := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,h88,h89,h90,h91,h92,h93,h94,h95,h96,h97,h98,h99,h100,h101,h102,h103,h104,h105,h106,h107,h108,h109,h110,h111,h112,h113,h114,h115,h116,h117,h118,h119,h120,h121,h122,h123,h124,h125,h126,h127,h128,h129,h130,h131,h132,h133,h134,h135,h136,h137,h138,h139,h140,h141,h142,h143,h144,h145,h146,h147,h148,h149,h150,h151,h152,h153,h154,h155,h156,h157,h158,h159,h160⟩ := hs
  exact ⟨quad10_first quad10_job000,
    quad10_row000 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    quad10_row001 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
    quad10_row002 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30,
    quad10_row003 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40,
    quad10_row004 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50,
    quad10_row005 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60,
    quad10_row006 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70,
    quad10_row007 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80,
    quad10_row008 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90,
    quad10_row009 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100,
    quad10_row010 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110,
    quad10_row011 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120,
    quad10_row012 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130,
    quad10_row013 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140,
    quad10_row014 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150,
    quad10_row015 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160⟩

theorem quad10_resolve (hs : Quad10Rest) : Slide10Test := arc10_low (quad10_integrals hs)

theorem quad10_uniform (hs : Quad10Rest) :
    ∃ ε > (0:ℝ), ∀ x p, Cap10Law x p → cap10D x p ≤ -ε :=
  slide10_uniform_iff.mp (quad10_resolve hs)

theorem gaussian_quad10_three {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h) (hs : Quad10Rest)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 :=
  arc10_three ha hp he (quad10_integrals hs) hm

end Selection
