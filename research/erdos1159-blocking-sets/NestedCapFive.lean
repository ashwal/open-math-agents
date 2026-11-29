import Sporadic21

/-! Nested cap-five witnesses in PG(2,13) obtained by adjoining points to the
21-point blocker of Blokhuis, Brouwer and Wilbrink (2003), §5.3. -/
namespace PG13Certificates.Sporadic

def additions : List Triple :=
  [(1,1,1), (1,1,3), (1,1,4), (1,2,5), (1,2,8), (1,2,11),
   (1,6,4), (1,11,1), (0,1,2)]

def nested (extra : Nat) : List Triple := S ++ additions.take extra

/-- Multiplicities of line loads 1, 2, 3, 4, 5 for sizes 21 through 30. -/
def spectrumAt : Nat → List Nat
  | 0 => [126, 36, 0, 9, 12]
  | 1 => [117, 41, 4, 8, 13]
  | 2 => [108, 47, 6, 8, 14]
  | 3 => [99, 53, 9, 6, 16]
  | 4 => [92, 55, 13, 6, 17]
  | 5 => [84, 61, 12, 8, 18]
  | 6 => [78, 61, 18, 6, 20]
  | 7 => [73, 60, 22, 7, 21]
  | 8 => [67, 62, 24, 7, 23]
  | 9 => [62, 63, 24, 10, 24]
  | _ => []

def validPrefix (extra : Nat) : Bool :=
  let points := nested extra
  let traces := lineTraces points
  points.length == 21 + extra && points.eraseDups.length == points.length &&
    points.all plane.contains && traces.length == 183 && loadsBetweenOneAndFive traces &&
    traces.any (fun row => row.length == 5) &&
    spectrumAt extra == secantSpectrum traces

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem nested_bounds : (List.range 10).all validPrefix = true := by decide
end PG13Certificates.Sporadic
