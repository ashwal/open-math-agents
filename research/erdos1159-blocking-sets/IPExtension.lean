import CapFive

/-! Nested cap-five witnesses in PG(2,13) obtained by adjoining points to the
1997 Illés–Pisinger 24-point blocker, using its projectively equivalent
representative splitPoints in CapFive. -/
namespace PG13Certificates.IPExtension

def additions : List Triple :=
  [(1, 5, 12), (1, 9, 1), (1, 6, 10), (1, 1, 12), (1, 7, 5), (1, 11, 6), (1, 6, 12), (1, 3, 4), (1, 11, 1), (1, 5, 2), (1, 11, 12), (1, 6, 7), (1, 3, 11), (1, 10, 6), (1, 12, 8), (1, 8, 5), (1, 1, 2), (1, 4, 3)]

def nested (extra : Nat) : List Triple := splitPoints ++ additions.take extra

/-- Multiplicities of line loads 1, 2, 3, 4, 5 for sizes 24 through 42. -/
def spectrumAt : Nat → List Nat
  | 0 => [117, 9, 33, 18, 6]
  | 1 => [109, 15, 31, 22, 6]
  | 2 => [101, 22, 27, 27, 6]
  | 3 => [94, 27, 24, 32, 6]
  | 4 => [87, 33, 19, 38, 6]
  | 5 => [81, 36, 18, 41, 7]
  | 6 => [76, 37, 18, 44, 8]
  | 7 => [73, 34, 19, 49, 8]
  | 8 => [68, 36, 18, 51, 10]
  | 9 => [64, 35, 21, 50, 13]
  | 10 => [61, 32, 25, 49, 16]
  | 11 => [57, 32, 27, 47, 20]
  | 12 => [53, 34, 24, 49, 23]
  | 13 => [50, 33, 25, 48, 27]
  | 14 => [46, 36, 21, 49, 31]
  | 15 => [43, 36, 21, 47, 36]
  | 16 => [39, 38, 22, 41, 43]
  | 17 => [37, 36, 24, 37, 49]
  | 18 => [33, 39, 24, 30, 57]
  | _ => []

def validPrefix (extra : Nat) : Bool :=
  let points := nested extra
  let traces := lineTraces points
  points.length == 24 + extra && points.eraseDups.length == points.length &&
    points.all plane.contains && traces.length == 183 && loadsBetweenOneAndFive traces &&
    traces.any (fun row => row.length == 5) &&
    spectrumAt extra == secantSpectrum traces

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem nested_bounds : (List.range 19).all validPrefix = true := by decide
end PG13Certificates.IPExtension
