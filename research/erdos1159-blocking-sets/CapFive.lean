import Std

/-! Coordinate certificates in PG(2,13). The split example is projectively equivalent to the
1997 Illés–Pisinger 24-point set. The remaining two use orbits of the displayed matrices.
Both points and lines are represented by their unique first-nonzero-coordinate-one triples.
The list `plane` enumerates all of them. -/
namespace PG13Certificates

abbrev Triple := Nat × Nat × Nat

def plane : List Triple :=
  ((List.range 13).flatMap fun y => (List.range 13).map fun z => (1,y,z)) ++
    ((List.range 13).map fun z => (0,1,z)) ++ [(0,0,1)]

def incident (l p : Triple) : Bool :=
  (l.1*p.1 + l.2.1*p.2.1 + l.2.2*p.2.2) % 13 == 0

def lineTraces (points : List Triple) : List (List Triple) :=
  plane.map fun l => points.filter (incident l)

def loadsBetweenOneAndFive (traces : List (List Triple)) : Bool :=
  traces.all fun ls => 1 ≤ ls.length && ls.length ≤ 5

def allHaveTangents (points : List Triple) (traces : List (List Triple)) : Bool :=
  let singles := traces.filter fun ls => ls.length == 1
  points.all fun p => singles.contains [p]

def secantSpectrum (traces : List (List Triple)) : List Nat :=
  let loads := traces.map List.length
  [1,2,3,4,5].map fun i => loads.count i

def inv13 (x : Nat) : Nat :=
  match x % 13 with
  | 1 => 1 | 2 => 7 | 3 => 9 | 4 => 10 | 5 => 8 | 6 => 11
  | 7 => 2 | 8 => 5 | 9 => 3 | 10 => 4 | 11 => 6 | 12 => 12 | _ => 0

def normalize (x y z : Nat) : Triple :=
  if x%13 != 0 then (1, (inv13 x*y)%13, (inv13 x*z)%13)
  else if y%13 != 0 then (0,1,(inv13 y*z)%13) else (0,0,1)

def singer (p : Triple) := normalize (2*p.1+p.2.1+p.2.2) (2*p.2.1+p.2.2)
  (7*p.1+7*p.2.1+9*p.2.2)
def split (p : Triple) := normalize p.1 (3*p.2.1) (9*p.2.2)
def homology (p : Triple) := normalize p.1 p.2.1 (3*p.2.2)

def invariant (g : Triple → Triple) (points : List Triple) : Bool :=
  (points.map g).all points.contains && points.all (points.map g).contains

def certifies (points : List Triple) (g : Triple → Triple) (size : Nat)
    (spectrum : List Nat) : Bool :=
  let traces := lineTraces points
  points.length == size && points.eraseDups.length == size && points.all plane.contains &&
    loadsBetweenOneAndFive traces && allHaveTangents points traces &&
    secantSpectrum traces == spectrum && invariant g points

def singerPoints : List Triple := [
  (0,1,4),
  (1,0,4),
  (1,0,9),
  (1,0,12),
  (1,1,2),
  (1,1,3),
  (1,1,4),
  (1,1,7),
  (1,1,11),
  (1,2,0),
  (1,2,5),
  (1,2,8),
  (1,2,10),
  (1,2,12),
  (1,3,9),
  (1,3,10),
  (1,4,5),
  (1,5,5),
  (1,6,5),
  (1,6,9),
  (1,7,1),
  (1,8,0),
  (1,8,7),
  (1,9,6),
  (1,9,12),
  (1,10,9),
  (1,11,4),
  (1,12,5),
  (1,12,9),
  (1,12,11)]

def splitPoints : List Triple := [
  (0,0,1),
  (0,1,0),
  (0,1,7),
  (0,1,8),
  (0,1,11),
  (1,0,0),
  (1,0,7),
  (1,0,8),
  (1,0,11),
  (1,1,5),
  (1,1,11),
  (1,3,6),
  (1,3,8),
  (1,4,0),
  (1,4,6),
  (1,4,7),
  (1,9,2),
  (1,9,7),
  (1,10,0),
  (1,10,5),
  (1,10,8),
  (1,12,0),
  (1,12,2),
  (1,12,11)]

def homologyPoints : List Triple := [
  (0,0,1),
  (1,0,4),
  (1,0,10),
  (1,0,12),
  (1,1,0),
  (1,2,7),
  (1,2,8),
  (1,2,11),
  (1,4,1),
  (1,4,3),
  (1,4,9),
  (1,5,0),
  (1,5,2),
  (1,5,5),
  (1,5,6),
  (1,6,0),
  (1,6,7),
  (1,6,8),
  (1,6,11),
  (1,9,7),
  (1,9,8),
  (1,9,11),
  (1,10,7),
  (1,10,8),
  (1,10,11),
  (1,11,4),
  (1,11,10),
  (1,11,12),
  (1,12,2),
  (1,12,5),
  (1,12,6)]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem coordinate_count : plane.length = 183 ∧ plane.eraseDups.length = 183 := by decide
theorem correct_inverses : ((List.range 12).map (· + 1)).all (fun a => a * inv13 a % 13 == 1) = true := by decide
theorem singer_certificate : certifies singerPoints singer 30 [69,48,27,21,18] = true := by decide
theorem split_certificate : certifies splitPoints split 24 [117,9,33,18,6] = true := by decide
theorem homology_certificate : certifies homologyPoints homology 31 [70,37,28,34,14] = true := by decide

#print axioms coordinate_count
#print axioms correct_inverses
#print axioms singer_certificate
#print axioms split_certificate
#print axioms homology_certificate
end PG13Certificates
