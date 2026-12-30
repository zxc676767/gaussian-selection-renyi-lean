import Quad10Units
import Quad10Defs

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096

theorem quad10_first (h0 : Quad10Job000) : 0 < arc10I 0 univ (arc10Score 0.9) :=
  quad10_mean_all quad10_iP0 quad10_iP900 (by norm_num [abs_le]) h0

theorem quad10_row000
    (h1 : Quad10Job001)
    (h2 : Quad10Job002)
    (h3 : Quad10Job003)
    (h4 : Quad10Job004)
    (h5 : Quad10Job005)
    (h6 : Quad10Job006)
    (h7 : Quad10Job007)
    (h8 : Quad10Job008)
    (h9 : Quad10Job009)
    (h10 : Quad10Job010) :
    Arc10Moments 0.9 1.34 1.625 0.34 0.725 2.09 2.39 (-0.841) (-1.152) :=
  ⟨quad10_mean_all quad10_iP1625 quad10_iP1340 (by norm_num [abs_le]) h1,
   quad10_mean_cut quad10_iP340 quad10_iP1340 (by norm_num [abs_le]) h2,
   ⟨quad10_cut quad10_iP0 quad10_iN841 quad10_iP900 quad10_iP1340 quad10_iP2090 quad10_iN841 (by norm_num [arc10B,abs_le]) h3,
     quad10_cut quad10_iP725 quad10_iN841 quad10_iP900 quad10_iP1340 quad10_iP2090 quad10_iN841 (by norm_num [arc10B,abs_le]) h4,
     quad10_cut quad10_iP0 quad10_iP340 quad10_iP900 quad10_iP1340 quad10_iP2090 quad10_iN841 (by norm_num [arc10B,abs_le]) h5,
     quad10_cut quad10_iP725 quad10_iP340 quad10_iP900 quad10_iP1340 quad10_iP2090 quad10_iN841 (by norm_num [arc10B,abs_le]) h6⟩,
   ⟨quad10_cut quad10_iP725 quad10_iN1152 quad10_iP900 quad10_iP1340 quad10_iP2390 quad10_iN1152 (by norm_num [arc10B,abs_le]) h7,
     quad10_cut quad10_iP1625 quad10_iN1152 quad10_iP900 quad10_iP1340 quad10_iP2390 quad10_iN1152 (by norm_num [arc10B,abs_le]) h8,
     quad10_cut quad10_iP725 quad10_iP340 quad10_iP900 quad10_iP1340 quad10_iP2390 quad10_iN1152 (by norm_num [arc10B,abs_le]) h9,
     quad10_cut quad10_iP1625 quad10_iP340 quad10_iP900 quad10_iP1340 quad10_iP2390 quad10_iN1152 (by norm_num [arc10B,abs_le]) h10⟩⟩

theorem quad10_row001
    (h11 : Quad10Job011)
    (h12 : Quad10Job012)
    (h13 : Quad10Job013)
    (h14 : Quad10Job014)
    (h15 : Quad10Job015)
    (h16 : Quad10Job016)
    (h17 : Quad10Job017)
    (h18 : Quad10Job018)
    (h19 : Quad10Job019)
    (h20 : Quad10Job020) :
    Arc10Moments 1.34 1.78 2.875 1.17 2.075 3.36 3.8 0.102 (-0.249) :=
  ⟨quad10_mean_all quad10_iP2875 quad10_iP1780 (by norm_num [abs_le]) h11,
   quad10_mean_cut quad10_iP1170 quad10_iP1780 (by norm_num [abs_le]) h12,
   ⟨quad10_cut quad10_iP0 quad10_iP102 quad10_iP1340 quad10_iP1780 quad10_iP3360 quad10_iP102 (by norm_num [arc10B,abs_le]) h13,
     quad10_cut quad10_iP2075 quad10_iP102 quad10_iP1340 quad10_iP1780 quad10_iP3360 quad10_iP102 (by norm_num [arc10B,abs_le]) h14,
     quad10_cut quad10_iP0 quad10_iP1170 quad10_iP1340 quad10_iP1780 quad10_iP3360 quad10_iP102 (by norm_num [arc10B,abs_le]) h15,
     quad10_cut quad10_iP2075 quad10_iP1170 quad10_iP1340 quad10_iP1780 quad10_iP3360 quad10_iP102 (by norm_num [arc10B,abs_le]) h16⟩,
   ⟨quad10_cut quad10_iP2075 quad10_iN249 quad10_iP1340 quad10_iP1780 quad10_iP3800 quad10_iN249 (by norm_num [arc10B,abs_le]) h17,
     quad10_cut quad10_iP2875 quad10_iN249 quad10_iP1340 quad10_iP1780 quad10_iP3800 quad10_iN249 (by norm_num [arc10B,abs_le]) h18,
     quad10_cut quad10_iP2075 quad10_iP1170 quad10_iP1340 quad10_iP1780 quad10_iP3800 quad10_iN249 (by norm_num [arc10B,abs_le]) h19,
     quad10_cut quad10_iP2875 quad10_iP1170 quad10_iP1340 quad10_iP1780 quad10_iP3800 quad10_iN249 (by norm_num [arc10B,abs_le]) h20⟩⟩

theorem quad10_row002
    (h21 : Quad10Job021)
    (h22 : Quad10Job022)
    (h23 : Quad10Job023)
    (h24 : Quad10Job024)
    (h25 : Quad10Job025)
    (h26 : Quad10Job026)
    (h27 : Quad10Job027)
    (h28 : Quad10Job028)
    (h29 : Quad10Job029)
    (h30 : Quad10Job030) :
    Arc10Moments 1.78 2.18 3.85 1.73 3.15 4.68 5.14 0.73 0.388 :=
  ⟨quad10_mean_all quad10_iP3850 quad10_iP2180 (by norm_num [abs_le]) h21,
   quad10_mean_cut quad10_iP1730 quad10_iP2180 (by norm_num [abs_le]) h22,
   ⟨quad10_cut quad10_iP0 quad10_iP730 quad10_iP1780 quad10_iP2180 quad10_iP4680 quad10_iP730 (by norm_num [arc10B,abs_le]) h23,
     quad10_cut quad10_iP3150 quad10_iP730 quad10_iP1780 quad10_iP2180 quad10_iP4680 quad10_iP730 (by norm_num [arc10B,abs_le]) h24,
     quad10_cut quad10_iP0 quad10_iP1730 quad10_iP1780 quad10_iP2180 quad10_iP4680 quad10_iP730 (by norm_num [arc10B,abs_le]) h25,
     quad10_cut quad10_iP3150 quad10_iP1730 quad10_iP1780 quad10_iP2180 quad10_iP4680 quad10_iP730 (by norm_num [arc10B,abs_le]) h26⟩,
   ⟨quad10_cut quad10_iP3150 quad10_iP388 quad10_iP1780 quad10_iP2180 quad10_iP5140 quad10_iP388 (by norm_num [arc10B,abs_le]) h27,
     quad10_cut quad10_iP3850 quad10_iP388 quad10_iP1780 quad10_iP2180 quad10_iP5140 quad10_iP388 (by norm_num [arc10B,abs_le]) h28,
     quad10_cut quad10_iP3150 quad10_iP1730 quad10_iP1780 quad10_iP2180 quad10_iP5140 quad10_iP388 (by norm_num [arc10B,abs_le]) h29,
     quad10_cut quad10_iP3850 quad10_iP1730 quad10_iP1780 quad10_iP2180 quad10_iP5140 quad10_iP388 (by norm_num [arc10B,abs_le]) h30⟩⟩

theorem quad10_row003
    (h31 : Quad10Job031)
    (h32 : Quad10Job032)
    (h33 : Quad10Job033)
    (h34 : Quad10Job034)
    (h35 : Quad10Job035)
    (h36 : Quad10Job036)
    (h37 : Quad10Job037)
    (h38 : Quad10Job038)
    (h39 : Quad10Job039)
    (h40 : Quad10Job040) :
    Arc10Moments 2.18 2.54 4.675 2.18 3.975 5.9 6.32 1.213 0.879 :=
  ⟨quad10_mean_all quad10_iP4675 quad10_iP2540 (by norm_num [abs_le]) h31,
   quad10_mean_cut quad10_iP2180 quad10_iP2540 (by norm_num [abs_le]) h32,
   ⟨quad10_cut quad10_iP0 quad10_iP1213 quad10_iP2180 quad10_iP2540 quad10_iP5900 quad10_iP1213 (by norm_num [arc10B,abs_le]) h33,
     quad10_cut quad10_iP3975 quad10_iP1213 quad10_iP2180 quad10_iP2540 quad10_iP5900 quad10_iP1213 (by norm_num [arc10B,abs_le]) h34,
     quad10_cut quad10_iP0 quad10_iP2180 quad10_iP2180 quad10_iP2540 quad10_iP5900 quad10_iP1213 (by norm_num [arc10B,abs_le]) h35,
     quad10_cut quad10_iP3975 quad10_iP2180 quad10_iP2180 quad10_iP2540 quad10_iP5900 quad10_iP1213 (by norm_num [arc10B,abs_le]) h36⟩,
   ⟨quad10_cut quad10_iP3975 quad10_iP879 quad10_iP2180 quad10_iP2540 quad10_iP6320 quad10_iP879 (by norm_num [arc10B,abs_le]) h37,
     quad10_cut quad10_iP4675 quad10_iP879 quad10_iP2180 quad10_iP2540 quad10_iP6320 quad10_iP879 (by norm_num [arc10B,abs_le]) h38,
     quad10_cut quad10_iP3975 quad10_iP2180 quad10_iP2180 quad10_iP2540 quad10_iP6320 quad10_iP879 (by norm_num [arc10B,abs_le]) h39,
     quad10_cut quad10_iP4675 quad10_iP2180 quad10_iP2180 quad10_iP2540 quad10_iP6320 quad10_iP879 (by norm_num [arc10B,abs_le]) h40⟩⟩

theorem quad10_row004
    (h41 : Quad10Job041)
    (h42 : Quad10Job042)
    (h43 : Quad10Job043)
    (h44 : Quad10Job044)
    (h45 : Quad10Job045)
    (h46 : Quad10Job046)
    (h47 : Quad10Job047)
    (h48 : Quad10Job048)
    (h49 : Quad10Job049)
    (h50 : Quad10Job050) :
    Arc10Moments 2.54 2.86 5.375 2.54 4.7 7.01 7.39 1.607 1.269 :=
  ⟨quad10_mean_all quad10_iP5375 quad10_iP2860 (by norm_num [abs_le]) h41,
   quad10_mean_cut quad10_iP2540 quad10_iP2860 (by norm_num [abs_le]) h42,
   ⟨quad10_cut quad10_iP0 quad10_iP1607 quad10_iP2540 quad10_iP2860 quad10_iP7010 quad10_iP1607 (by norm_num [arc10B,abs_le]) h43,
     quad10_cut quad10_iP4700 quad10_iP1607 quad10_iP2540 quad10_iP2860 quad10_iP7010 quad10_iP1607 (by norm_num [arc10B,abs_le]) h44,
     quad10_cut quad10_iP0 quad10_iP2540 quad10_iP2540 quad10_iP2860 quad10_iP7010 quad10_iP1607 (by norm_num [arc10B,abs_le]) h45,
     quad10_cut quad10_iP4700 quad10_iP2540 quad10_iP2540 quad10_iP2860 quad10_iP7010 quad10_iP1607 (by norm_num [arc10B,abs_le]) h46⟩,
   ⟨quad10_cut quad10_iP4700 quad10_iP1269 quad10_iP2540 quad10_iP2860 quad10_iP7390 quad10_iP1269 (by norm_num [arc10B,abs_le]) h47,
     quad10_cut quad10_iP5375 quad10_iP1269 quad10_iP2540 quad10_iP2860 quad10_iP7390 quad10_iP1269 (by norm_num [arc10B,abs_le]) h48,
     quad10_cut quad10_iP4700 quad10_iP2540 quad10_iP2540 quad10_iP2860 quad10_iP7390 quad10_iP1269 (by norm_num [arc10B,abs_le]) h49,
     quad10_cut quad10_iP5375 quad10_iP2540 quad10_iP2540 quad10_iP2860 quad10_iP7390 quad10_iP1269 (by norm_num [arc10B,abs_le]) h50⟩⟩

theorem quad10_row005
    (h51 : Quad10Job051)
    (h52 : Quad10Job052)
    (h53 : Quad10Job053)
    (h54 : Quad10Job054)
    (h55 : Quad10Job055)
    (h56 : Quad10Job056)
    (h57 : Quad10Job057)
    (h58 : Quad10Job058)
    (h59 : Quad10Job059)
    (h60 : Quad10Job060) :
    Arc10Moments 2.86 3.15 6 2.86 5.325 8.01 8.35 1.945 1.598 :=
  ⟨quad10_mean_all quad10_iP6000 quad10_iP3150 (by norm_num [abs_le]) h51,
   quad10_mean_cut quad10_iP2860 quad10_iP3150 (by norm_num [abs_le]) h52,
   ⟨quad10_cut quad10_iP0 quad10_iP1945 quad10_iP2860 quad10_iP3150 quad10_iP8010 quad10_iP1945 (by norm_num [arc10B,abs_le]) h53,
     quad10_cut quad10_iP5325 quad10_iP1945 quad10_iP2860 quad10_iP3150 quad10_iP8010 quad10_iP1945 (by norm_num [arc10B,abs_le]) h54,
     quad10_cut quad10_iP0 quad10_iP2860 quad10_iP2860 quad10_iP3150 quad10_iP8010 quad10_iP1945 (by norm_num [arc10B,abs_le]) h55,
     quad10_cut quad10_iP5325 quad10_iP2860 quad10_iP2860 quad10_iP3150 quad10_iP8010 quad10_iP1945 (by norm_num [arc10B,abs_le]) h56⟩,
   ⟨quad10_cut quad10_iP5325 quad10_iP1598 quad10_iP2860 quad10_iP3150 quad10_iP8350 quad10_iP1598 (by norm_num [arc10B,abs_le]) h57,
     quad10_cut quad10_iP6000 quad10_iP1598 quad10_iP2860 quad10_iP3150 quad10_iP8350 quad10_iP1598 (by norm_num [arc10B,abs_le]) h58,
     quad10_cut quad10_iP5325 quad10_iP2860 quad10_iP2860 quad10_iP3150 quad10_iP8350 quad10_iP1598 (by norm_num [arc10B,abs_le]) h59,
     quad10_cut quad10_iP6000 quad10_iP2860 quad10_iP2860 quad10_iP3150 quad10_iP8350 quad10_iP1598 (by norm_num [arc10B,abs_le]) h60⟩⟩

theorem quad10_row006
    (h61 : Quad10Job061)
    (h62 : Quad10Job062)
    (h63 : Quad10Job063)
    (h64 : Quad10Job064)
    (h65 : Quad10Job065)
    (h66 : Quad10Job066)
    (h67 : Quad10Job067)
    (h68 : Quad10Job068)
    (h69 : Quad10Job069)
    (h70 : Quad10Job070) :
    Arc10Moments 3.15 3.42 6.575 3.16 5.9 8.93 9.23 2.238 1.894 :=
  ⟨quad10_mean_all quad10_iP6575 quad10_iP3420 (by norm_num [abs_le]) h61,
   quad10_mean_cut quad10_iP3160 quad10_iP3420 (by norm_num [abs_le]) h62,
   ⟨quad10_cut quad10_iP0 quad10_iP2238 quad10_iP3150 quad10_iP3420 quad10_iP8930 quad10_iP2238 (by norm_num [arc10B,abs_le]) h63,
     quad10_cut quad10_iP5900 quad10_iP2238 quad10_iP3150 quad10_iP3420 quad10_iP8930 quad10_iP2238 (by norm_num [arc10B,abs_le]) h64,
     quad10_cut quad10_iP0 quad10_iP3160 quad10_iP3150 quad10_iP3420 quad10_iP8930 quad10_iP2238 (by norm_num [arc10B,abs_le]) h65,
     quad10_cut quad10_iP5900 quad10_iP3160 quad10_iP3150 quad10_iP3420 quad10_iP8930 quad10_iP2238 (by norm_num [arc10B,abs_le]) h66⟩,
   ⟨quad10_cut quad10_iP5900 quad10_iP1894 quad10_iP3150 quad10_iP3420 quad10_iP9230 quad10_iP1894 (by norm_num [arc10B,abs_le]) h67,
     quad10_cut quad10_iP6575 quad10_iP1894 quad10_iP3150 quad10_iP3420 quad10_iP9230 quad10_iP1894 (by norm_num [arc10B,abs_le]) h68,
     quad10_cut quad10_iP5900 quad10_iP3160 quad10_iP3150 quad10_iP3420 quad10_iP9230 quad10_iP1894 (by norm_num [arc10B,abs_le]) h69,
     quad10_cut quad10_iP6575 quad10_iP3160 quad10_iP3150 quad10_iP3420 quad10_iP9230 quad10_iP1894 (by norm_num [arc10B,abs_le]) h70⟩⟩

theorem quad10_row007
    (h71 : Quad10Job071)
    (h72 : Quad10Job072)
    (h73 : Quad10Job073)
    (h74 : Quad10Job074)
    (h75 : Quad10Job075)
    (h76 : Quad10Job076)
    (h77 : Quad10Job077)
    (h78 : Quad10Job078)
    (h79 : Quad10Job079)
    (h80 : Quad10Job080) :
    Arc10Moments 3.42 3.66 7.075 3.41 6.425 9.75 10.03 2.544 2.164 :=
  ⟨quad10_mean_all quad10_iP7075 quad10_iP3660 (by norm_num [abs_le]) h71,
   quad10_mean_cut quad10_iP3410 quad10_iP3660 (by norm_num [abs_le]) h72,
   ⟨quad10_cut quad10_iP0 quad10_iP2544 quad10_iP3420 quad10_iP3660 quad10_iP9750 quad10_iP2544 (by norm_num [arc10B,abs_le]) h73,
     quad10_cut quad10_iP6425 quad10_iP2544 quad10_iP3420 quad10_iP3660 quad10_iP9750 quad10_iP2544 (by norm_num [arc10B,abs_le]) h74,
     quad10_cut quad10_iP0 quad10_iP3410 quad10_iP3420 quad10_iP3660 quad10_iP9750 quad10_iP2544 (by norm_num [arc10B,abs_le]) h75,
     quad10_cut quad10_iP6425 quad10_iP3410 quad10_iP3420 quad10_iP3660 quad10_iP9750 quad10_iP2544 (by norm_num [arc10B,abs_le]) h76⟩,
   ⟨quad10_cut quad10_iP6425 quad10_iP2164 quad10_iP3420 quad10_iP3660 quad10_iP10030 quad10_iP2164 (by norm_num [arc10B,abs_le]) h77,
     quad10_cut quad10_iP7075 quad10_iP2164 quad10_iP3420 quad10_iP3660 quad10_iP10030 quad10_iP2164 (by norm_num [arc10B,abs_le]) h78,
     quad10_cut quad10_iP6425 quad10_iP3410 quad10_iP3420 quad10_iP3660 quad10_iP10030 quad10_iP2164 (by norm_num [arc10B,abs_le]) h79,
     quad10_cut quad10_iP7075 quad10_iP3410 quad10_iP3420 quad10_iP3660 quad10_iP10030 quad10_iP2164 (by norm_num [arc10B,abs_le]) h80⟩⟩

theorem quad10_row008
    (h81 : Quad10Job081)
    (h82 : Quad10Job082)
    (h83 : Quad10Job083)
    (h84 : Quad10Job084)
    (h85 : Quad10Job085)
    (h86 : Quad10Job086)
    (h87 : Quad10Job087)
    (h88 : Quad10Job088)
    (h89 : Quad10Job089)
    (h90 : Quad10Job090) :
    Arc10Moments 3.66 3.88 7.525 3.65 6.95 10.5 10.76 2.774 2.396 :=
  ⟨quad10_mean_all quad10_iP7525 quad10_iP3880 (by norm_num [abs_le]) h81,
   quad10_mean_cut quad10_iP3650 quad10_iP3880 (by norm_num [abs_le]) h82,
   ⟨quad10_cut quad10_iP0 quad10_iP2774 quad10_iP3660 quad10_iP3880 quad10_iP10500 quad10_iP2774 (by norm_num [arc10B,abs_le]) h83,
     quad10_cut quad10_iP6950 quad10_iP2774 quad10_iP3660 quad10_iP3880 quad10_iP10500 quad10_iP2774 (by norm_num [arc10B,abs_le]) h84,
     quad10_cut quad10_iP0 quad10_iP3650 quad10_iP3660 quad10_iP3880 quad10_iP10500 quad10_iP2774 (by norm_num [arc10B,abs_le]) h85,
     quad10_cut quad10_iP6950 quad10_iP3650 quad10_iP3660 quad10_iP3880 quad10_iP10500 quad10_iP2774 (by norm_num [arc10B,abs_le]) h86⟩,
   ⟨quad10_cut quad10_iP6950 quad10_iP2396 quad10_iP3660 quad10_iP3880 quad10_iP10760 quad10_iP2396 (by norm_num [arc10B,abs_le]) h87,
     quad10_cut quad10_iP7525 quad10_iP2396 quad10_iP3660 quad10_iP3880 quad10_iP10760 quad10_iP2396 (by norm_num [arc10B,abs_le]) h88,
     quad10_cut quad10_iP6950 quad10_iP3650 quad10_iP3660 quad10_iP3880 quad10_iP10760 quad10_iP2396 (by norm_num [arc10B,abs_le]) h89,
     quad10_cut quad10_iP7525 quad10_iP3650 quad10_iP3660 quad10_iP3880 quad10_iP10760 quad10_iP2396 (by norm_num [arc10B,abs_le]) h90⟩⟩

theorem quad10_row009
    (h91 : Quad10Job091)
    (h92 : Quad10Job092)
    (h93 : Quad10Job093)
    (h94 : Quad10Job094)
    (h95 : Quad10Job095)
    (h96 : Quad10Job096)
    (h97 : Quad10Job097)
    (h98 : Quad10Job098)
    (h99 : Quad10Job099)
    (h100 : Quad10Job100) :
    Arc10Moments 3.88 4.09 7.95 3.87 7.35 11.18 11.42 3.033 2.633 :=
  ⟨quad10_mean_all quad10_iP7950 quad10_iP4090 (by norm_num [abs_le]) h91,
   quad10_mean_cut quad10_iP3870 quad10_iP4090 (by norm_num [abs_le]) h92,
   ⟨quad10_cut quad10_iP0 quad10_iP3033 quad10_iP3880 quad10_iP4090 quad10_iP11180 quad10_iP3033 (by norm_num [arc10B,abs_le]) h93,
     quad10_cut quad10_iP7350 quad10_iP3033 quad10_iP3880 quad10_iP4090 quad10_iP11180 quad10_iP3033 (by norm_num [arc10B,abs_le]) h94,
     quad10_cut quad10_iP0 quad10_iP3870 quad10_iP3880 quad10_iP4090 quad10_iP11180 quad10_iP3033 (by norm_num [arc10B,abs_le]) h95,
     quad10_cut quad10_iP7350 quad10_iP3870 quad10_iP3880 quad10_iP4090 quad10_iP11180 quad10_iP3033 (by norm_num [arc10B,abs_le]) h96⟩,
   ⟨quad10_cut quad10_iP7350 quad10_iP2633 quad10_iP3880 quad10_iP4090 quad10_iP11420 quad10_iP2633 (by norm_num [arc10B,abs_le]) h97,
     quad10_cut quad10_iP7950 quad10_iP2633 quad10_iP3880 quad10_iP4090 quad10_iP11420 quad10_iP2633 (by norm_num [arc10B,abs_le]) h98,
     quad10_cut quad10_iP7350 quad10_iP3870 quad10_iP3880 quad10_iP4090 quad10_iP11420 quad10_iP2633 (by norm_num [arc10B,abs_le]) h99,
     quad10_cut quad10_iP7950 quad10_iP3870 quad10_iP3880 quad10_iP4090 quad10_iP11420 quad10_iP2633 (by norm_num [arc10B,abs_le]) h100⟩⟩

theorem quad10_row010
    (h101 : Quad10Job101)
    (h102 : Quad10Job102)
    (h103 : Quad10Job103)
    (h104 : Quad10Job104)
    (h105 : Quad10Job105)
    (h106 : Quad10Job106)
    (h107 : Quad10Job107)
    (h108 : Quad10Job108)
    (h109 : Quad10Job109)
    (h110 : Quad10Job110) :
    Arc10Moments 4.09 4.29 8.375 4.08 7.75 11.83 12.05 3.264 2.858 :=
  ⟨quad10_mean_all quad10_iP8375 quad10_iP4290 (by norm_num [abs_le]) h101,
   quad10_mean_cut quad10_iP4080 quad10_iP4290 (by norm_num [abs_le]) h102,
   ⟨quad10_cut quad10_iP0 quad10_iP3264 quad10_iP4090 quad10_iP4290 quad10_iP11830 quad10_iP3264 (by norm_num [arc10B,abs_le]) h103,
     quad10_cut quad10_iP7750 quad10_iP3264 quad10_iP4090 quad10_iP4290 quad10_iP11830 quad10_iP3264 (by norm_num [arc10B,abs_le]) h104,
     quad10_cut quad10_iP0 quad10_iP4080 quad10_iP4090 quad10_iP4290 quad10_iP11830 quad10_iP3264 (by norm_num [arc10B,abs_le]) h105,
     quad10_cut quad10_iP7750 quad10_iP4080 quad10_iP4090 quad10_iP4290 quad10_iP11830 quad10_iP3264 (by norm_num [arc10B,abs_le]) h106⟩,
   ⟨quad10_cut quad10_iP7750 quad10_iP2858 quad10_iP4090 quad10_iP4290 quad10_iP12050 quad10_iP2858 (by norm_num [arc10B,abs_le]) h107,
     quad10_cut quad10_iP8375 quad10_iP2858 quad10_iP4090 quad10_iP4290 quad10_iP12050 quad10_iP2858 (by norm_num [arc10B,abs_le]) h108,
     quad10_cut quad10_iP7750 quad10_iP4080 quad10_iP4090 quad10_iP4290 quad10_iP12050 quad10_iP2858 (by norm_num [arc10B,abs_le]) h109,
     quad10_cut quad10_iP8375 quad10_iP4080 quad10_iP4090 quad10_iP4290 quad10_iP12050 quad10_iP2858 (by norm_num [arc10B,abs_le]) h110⟩⟩

theorem quad10_row011
    (h111 : Quad10Job111)
    (h112 : Quad10Job112)
    (h113 : Quad10Job113)
    (h114 : Quad10Job114)
    (h115 : Quad10Job115)
    (h116 : Quad10Job116)
    (h117 : Quad10Job117)
    (h118 : Quad10Job118)
    (h119 : Quad10Job119)
    (h120 : Quad10Job120) :
    Arc10Moments 4.29 4.47 8.725 4.27 8.1 12.42 12.64 3.54 3.06 :=
  ⟨quad10_mean_all quad10_iP8725 quad10_iP4470 (by norm_num [abs_le]) h111,
   quad10_mean_cut quad10_iP4270 quad10_iP4470 (by norm_num [abs_le]) h112,
   ⟨quad10_cut quad10_iP0 quad10_iP3540 quad10_iP4290 quad10_iP4470 quad10_iP12420 quad10_iP3540 (by norm_num [arc10B,abs_le]) h113,
     quad10_cut quad10_iP8100 quad10_iP3540 quad10_iP4290 quad10_iP4470 quad10_iP12420 quad10_iP3540 (by norm_num [arc10B,abs_le]) h114,
     quad10_cut quad10_iP0 quad10_iP4270 quad10_iP4290 quad10_iP4470 quad10_iP12420 quad10_iP3540 (by norm_num [arc10B,abs_le]) h115,
     quad10_cut quad10_iP8100 quad10_iP4270 quad10_iP4290 quad10_iP4470 quad10_iP12420 quad10_iP3540 (by norm_num [arc10B,abs_le]) h116⟩,
   ⟨quad10_cut quad10_iP8100 quad10_iP3060 quad10_iP4290 quad10_iP4470 quad10_iP12640 quad10_iP3060 (by norm_num [arc10B,abs_le]) h117,
     quad10_cut quad10_iP8725 quad10_iP3060 quad10_iP4290 quad10_iP4470 quad10_iP12640 quad10_iP3060 (by norm_num [arc10B,abs_le]) h118,
     quad10_cut quad10_iP8100 quad10_iP4270 quad10_iP4290 quad10_iP4470 quad10_iP12640 quad10_iP3060 (by norm_num [arc10B,abs_le]) h119,
     quad10_cut quad10_iP8725 quad10_iP4270 quad10_iP4290 quad10_iP4470 quad10_iP12640 quad10_iP3060 (by norm_num [arc10B,abs_le]) h120⟩⟩

theorem quad10_row012
    (h121 : Quad10Job121)
    (h122 : Quad10Job122)
    (h123 : Quad10Job123)
    (h124 : Quad10Job124)
    (h125 : Quad10Job125)
    (h126 : Quad10Job126)
    (h127 : Quad10Job127)
    (h128 : Quad10Job128)
    (h129 : Quad10Job129)
    (h130 : Quad10Job130) :
    Arc10Moments 4.47 4.64 9.075 4.44 8.5 12.98 13.18 3.679 3.248 :=
  ⟨quad10_mean_all quad10_iP9075 quad10_iP4640 (by norm_num [abs_le]) h121,
   quad10_mean_cut quad10_iP4440 quad10_iP4640 (by norm_num [abs_le]) h122,
   ⟨quad10_cut quad10_iP0 quad10_iP3679 quad10_iP4470 quad10_iP4640 quad10_iP12980 quad10_iP3679 (by norm_num [arc10B,abs_le]) h123,
     quad10_cut quad10_iP8500 quad10_iP3679 quad10_iP4470 quad10_iP4640 quad10_iP12980 quad10_iP3679 (by norm_num [arc10B,abs_le]) h124,
     quad10_cut quad10_iP0 quad10_iP4440 quad10_iP4470 quad10_iP4640 quad10_iP12980 quad10_iP3679 (by norm_num [arc10B,abs_le]) h125,
     quad10_cut quad10_iP8500 quad10_iP4440 quad10_iP4470 quad10_iP4640 quad10_iP12980 quad10_iP3679 (by norm_num [arc10B,abs_le]) h126⟩,
   ⟨quad10_cut quad10_iP8500 quad10_iP3248 quad10_iP4470 quad10_iP4640 quad10_iP13180 quad10_iP3248 (by norm_num [arc10B,abs_le]) h127,
     quad10_cut quad10_iP9075 quad10_iP3248 quad10_iP4470 quad10_iP4640 quad10_iP13180 quad10_iP3248 (by norm_num [arc10B,abs_le]) h128,
     quad10_cut quad10_iP8500 quad10_iP4440 quad10_iP4470 quad10_iP4640 quad10_iP13180 quad10_iP3248 (by norm_num [arc10B,abs_le]) h129,
     quad10_cut quad10_iP9075 quad10_iP4440 quad10_iP4470 quad10_iP4640 quad10_iP13180 quad10_iP3248 (by norm_num [arc10B,abs_le]) h130⟩⟩

theorem quad10_row013
    (h131 : Quad10Job131)
    (h132 : Quad10Job132)
    (h133 : Quad10Job133)
    (h134 : Quad10Job134)
    (h135 : Quad10Job135)
    (h136 : Quad10Job136)
    (h137 : Quad10Job137)
    (h138 : Quad10Job138)
    (h139 : Quad10Job139)
    (h140 : Quad10Job140) :
    Arc10Moments 4.64 4.79 9.4 4.6 8.825 13.48 13.68 3.874 3.411 :=
  ⟨quad10_mean_all quad10_iP9400 quad10_iP4790 (by norm_num [abs_le]) h131,
   quad10_mean_cut quad10_iP4600 quad10_iP4790 (by norm_num [abs_le]) h132,
   ⟨quad10_cut quad10_iP0 quad10_iP3874 quad10_iP4640 quad10_iP4790 quad10_iP13480 quad10_iP3874 (by norm_num [arc10B,abs_le]) h133,
     quad10_cut quad10_iP8825 quad10_iP3874 quad10_iP4640 quad10_iP4790 quad10_iP13480 quad10_iP3874 (by norm_num [arc10B,abs_le]) h134,
     quad10_cut quad10_iP0 quad10_iP4600 quad10_iP4640 quad10_iP4790 quad10_iP13480 quad10_iP3874 (by norm_num [arc10B,abs_le]) h135,
     quad10_cut quad10_iP8825 quad10_iP4600 quad10_iP4640 quad10_iP4790 quad10_iP13480 quad10_iP3874 (by norm_num [arc10B,abs_le]) h136⟩,
   ⟨quad10_cut quad10_iP8825 quad10_iP3411 quad10_iP4640 quad10_iP4790 quad10_iP13680 quad10_iP3411 (by norm_num [arc10B,abs_le]) h137,
     quad10_cut quad10_iP9400 quad10_iP3411 quad10_iP4640 quad10_iP4790 quad10_iP13680 quad10_iP3411 (by norm_num [arc10B,abs_le]) h138,
     quad10_cut quad10_iP8825 quad10_iP4600 quad10_iP4640 quad10_iP4790 quad10_iP13680 quad10_iP3411 (by norm_num [arc10B,abs_le]) h139,
     quad10_cut quad10_iP9400 quad10_iP4600 quad10_iP4640 quad10_iP4790 quad10_iP13680 quad10_iP3411 (by norm_num [arc10B,abs_le]) h140⟩⟩

theorem quad10_row014
    (h141 : Quad10Job141)
    (h142 : Quad10Job142)
    (h143 : Quad10Job143)
    (h144 : Quad10Job144)
    (h145 : Quad10Job145)
    (h146 : Quad10Job146)
    (h147 : Quad10Job147)
    (h148 : Quad10Job148)
    (h149 : Quad10Job149)
    (h150 : Quad10Job150) :
    Arc10Moments 4.79 4.93 9.675 4.75 9.125 13.94 14.12 3.995 3.575 :=
  ⟨quad10_mean_all quad10_iP9675 quad10_iP4930 (by norm_num [abs_le]) h141,
   quad10_mean_cut quad10_iP4750 quad10_iP4930 (by norm_num [abs_le]) h142,
   ⟨quad10_cut quad10_iP0 quad10_iP3995 quad10_iP4790 quad10_iP4930 quad10_iP13940 quad10_iP3995 (by norm_num [arc10B,abs_le]) h143,
     quad10_cut quad10_iP9125 quad10_iP3995 quad10_iP4790 quad10_iP4930 quad10_iP13940 quad10_iP3995 (by norm_num [arc10B,abs_le]) h144,
     quad10_cut quad10_iP0 quad10_iP4750 quad10_iP4790 quad10_iP4930 quad10_iP13940 quad10_iP3995 (by norm_num [arc10B,abs_le]) h145,
     quad10_cut quad10_iP9125 quad10_iP4750 quad10_iP4790 quad10_iP4930 quad10_iP13940 quad10_iP3995 (by norm_num [arc10B,abs_le]) h146⟩,
   ⟨quad10_cut quad10_iP9125 quad10_iP3575 quad10_iP4790 quad10_iP4930 quad10_iP14120 quad10_iP3575 (by norm_num [arc10B,abs_le]) h147,
     quad10_cut quad10_iP9675 quad10_iP3575 quad10_iP4790 quad10_iP4930 quad10_iP14120 quad10_iP3575 (by norm_num [arc10B,abs_le]) h148,
     quad10_cut quad10_iP9125 quad10_iP4750 quad10_iP4790 quad10_iP4930 quad10_iP14120 quad10_iP3575 (by norm_num [arc10B,abs_le]) h149,
     quad10_cut quad10_iP9675 quad10_iP4750 quad10_iP4790 quad10_iP4930 quad10_iP14120 quad10_iP3575 (by norm_num [arc10B,abs_le]) h150⟩⟩

theorem quad10_row015
    (h151 : Quad10Job151)
    (h152 : Quad10Job152)
    (h153 : Quad10Job153)
    (h154 : Quad10Job154)
    (h155 : Quad10Job155)
    (h156 : Quad10Job156)
    (h157 : Quad10Job157)
    (h158 : Quad10Job158)
    (h159 : Quad10Job159)
    (h160 : Quad10Job160) :
    Arc10Moments 4.93 5 9.825 4.82 9.225 14.27 14.43 4.132 3.714 :=
  ⟨quad10_mean_all quad10_iP9825 quad10_iP5000 (by norm_num [abs_le]) h151,
   quad10_mean_cut quad10_iP4820 quad10_iP5000 (by norm_num [abs_le]) h152,
   ⟨quad10_cut quad10_iP0 quad10_iP4132 quad10_iP4930 quad10_iP5000 quad10_iP14270 quad10_iP4132 (by norm_num [arc10B,abs_le]) h153,
     quad10_cut quad10_iP9225 quad10_iP4132 quad10_iP4930 quad10_iP5000 quad10_iP14270 quad10_iP4132 (by norm_num [arc10B,abs_le]) h154,
     quad10_cut quad10_iP0 quad10_iP4820 quad10_iP4930 quad10_iP5000 quad10_iP14270 quad10_iP4132 (by norm_num [arc10B,abs_le]) h155,
     quad10_cut quad10_iP9225 quad10_iP4820 quad10_iP4930 quad10_iP5000 quad10_iP14270 quad10_iP4132 (by norm_num [arc10B,abs_le]) h156⟩,
   ⟨quad10_cut quad10_iP9225 quad10_iP3714 quad10_iP4930 quad10_iP5000 quad10_iP14430 quad10_iP3714 (by norm_num [arc10B,abs_le]) h157,
     quad10_cut quad10_iP9825 quad10_iP3714 quad10_iP4930 quad10_iP5000 quad10_iP14430 quad10_iP3714 (by norm_num [arc10B,abs_le]) h158,
     quad10_cut quad10_iP9225 quad10_iP4820 quad10_iP4930 quad10_iP5000 quad10_iP14430 quad10_iP3714 (by norm_num [arc10B,abs_le]) h159,
     quad10_cut quad10_iP9825 quad10_iP4820 quad10_iP4930 quad10_iP5000 quad10_iP14430 quad10_iP3714 (by norm_num [arc10B,abs_le]) h160⟩⟩

end Selection
