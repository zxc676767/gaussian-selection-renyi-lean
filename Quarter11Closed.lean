import Quarter11Span
import Quarter11Cell01
import Quarter11Cell02
import Quarter11Cell03
import Quarter11Cell04
import Quarter11Cell05
import Quarter11Cell06
import Quarter11Cell07
import Quarter11Cell08
import Quarter11Cell09
import Quarter11Cell10
import Quarter11Cell11
import Quarter11Cell12
import Quarter11Cell13
import Quarter11Cell14

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem quarter11_span_01 : Quarter11Span (11125620) (30000000) :=
  (quarter11_interval (d := quarter11Stored01) (y := (30000000))
    quarter11_column_01 quarter11_check_01).span

theorem quarter11_span_02 : Quarter11Span (7017758) (11125620) :=
  (quarter11_interval (d := quarter11Stored02) (y := (11125620))
    quarter11_column_02 quarter11_check_02).span

theorem quarter11_span_03 : Quarter11Span (4537968) (7017758) :=
  (quarter11_interval (d := quarter11Stored03) (y := (7017758))
    quarter11_column_03 quarter11_check_03).span

theorem quarter11_span_04 : Quarter11Span (2608219) (4537968) :=
  (quarter11_interval (d := quarter11Stored04) (y := (4537968))
    quarter11_column_04 quarter11_check_04).span

theorem quarter11_span_05 : Quarter11Span (861879) (2608219) :=
  (quarter11_interval (d := quarter11Stored05) (y := (2608219))
    quarter11_column_05 quarter11_check_05).span

theorem quarter11_span_06 : Quarter11Span (-901623) (861879) :=
  (quarter11_interval (d := quarter11Stored06) (y := (861879))
    quarter11_column_06 quarter11_check_06).span

theorem quarter11_span_07 : Quarter11Span (-2862044) (-901623) :=
  (quarter11_interval (d := quarter11Stored07) (y := (-901623))
    quarter11_column_07 quarter11_check_07).span

theorem quarter11_span_08 : Quarter11Span (-5171266) (-2862044) :=
  (quarter11_interval (d := quarter11Stored08) (y := (-2862044))
    quarter11_column_08 quarter11_check_08).span

theorem quarter11_span_09 : Quarter11Span (-8137955) (-5171266) :=
  (quarter11_interval (d := quarter11Stored09) (y := (-5171266))
    quarter11_column_09 quarter11_check_09).span

theorem quarter11_span_10 : Quarter11Span (-12093006) (-8137955) :=
  (quarter11_interval (d := quarter11Stored10) (y := (-8137955))
    quarter11_column_10 quarter11_check_10).span

theorem quarter11_span_11 : Quarter11Span (-17215469) (-12093006) :=
  (quarter11_interval (d := quarter11Stored11) (y := (-12093006))
    quarter11_column_11 quarter11_check_11).span

theorem quarter11_span_12 : Quarter11Span (-23032241) (-17215469) :=
  (quarter11_interval (d := quarter11Stored12) (y := (-17215469))
    quarter11_column_12 quarter11_check_12).span

theorem quarter11_span_13 : Quarter11Span (-28174016) (-23032241) :=
  (quarter11_interval (d := quarter11Stored13) (y := (-23032241))
    quarter11_column_13 quarter11_check_13).span

theorem quarter11_span_14 : Quarter11Span (-30000000) (-28174016) :=
  (quarter11_interval (d := quarter11Stored14) (y := (-28174016))
    quarter11_column_14 quarter11_check_14).span

theorem quarter11_closed : Quarter11Span (-30000000) 30000000 :=
  quarter11_span_14.join (
    quarter11_span_13.join (
    quarter11_span_12.join (
    quarter11_span_11.join (
    quarter11_span_10.join (
    quarter11_span_09.join (
    quarter11_span_08.join (
    quarter11_span_07.join (
    quarter11_span_06.join (
    quarter11_span_05.join (
    quarter11_span_04.join (
    quarter11_span_03.join (
    quarter11_span_02.join (
    quarter11_span_01)))))))))))))

end Selection
