import CapFive

/-! Nested blockers obtained by deleting points from a capped blocking set
found independently by annealing on the orbits of diag(1,3,9). -/
namespace PG13Certificates.LocalCapFive

def base : List Triple :=
  [(1, 1, 3), (1, 1, 8), (1, 1, 12), (1, 2, 1), (1, 2, 6), (1, 3, 1), (1, 3, 3), (1, 3, 4), (1, 3, 7), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 5), (1, 6, 2), (1, 6, 9), (1, 7, 1), (1, 7, 10), (1, 8, 9), (1, 8, 10), (1, 8, 12), (1, 9, 1), (1, 9, 9), (1, 9, 10), (1, 9, 11), (1, 10, 1), (1, 10, 2), (1, 10, 12), (1, 11, 3), (1, 11, 4), (1, 11, 12), (1, 12, 3), (1, 12, 6), (1, 12, 10), (0, 0, 1)]

def additions : List Triple :=
  [(1, 7, 4), (1, 6, 6), (1, 6, 0), (1, 4, 9), (1, 4, 5), (1, 2, 5), (1, 2, 0), (1, 1, 9), (1, 0, 6), (1, 0, 5), (1, 0, 2)]

def nested (extra : Nat) : List Triple := base ++ additions.take extra

/-- Multiplicities of line loads 1, 2, 3, 4, 5 for sizes 35 through 46. -/
def spectrumAt : Nat → List Nat
  | 0 => [61, 23, 30, 52, 17]
  | 1 => [58, 23, 27, 56, 19]
  | 2 => [55, 23, 25, 58, 22]
  | 3 => [53, 21, 24, 60, 25]
  | 4 => [50, 23, 18, 64, 28]
  | 5 => [48, 21, 19, 62, 33]
  | 6 => [46, 20, 18, 61, 38]
  | 7 => [44, 20, 15, 61, 43]
  | 8 => [41, 21, 16, 54, 51]
  | 9 => [38, 23, 15, 48, 59]
  | 10 => [36, 23, 15, 42, 67]
  | 11 => [34, 24, 13, 37, 75]
  | _ => []

def validPrefix (extra : Nat) : Bool :=
  let points := nested extra
  let traces := lineTraces points
  points.length == 35 + extra && points.eraseDups.length == points.length &&
    points.all plane.contains && traces.length == 183 && loadsBetweenOneAndFive traces &&
    traces.any (fun row => row.length == 5) &&
    spectrumAt extra == secantSpectrum traces

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem nested_bounds : (List.range 12).all validPrefix = true := by decide
theorem split_endpoint : invariant split (nested 11) = true ∧
    ((nested 11).filter fun p => split p == p) = [(0,0,1)] := by decide
end PG13Certificates.LocalCapFive
