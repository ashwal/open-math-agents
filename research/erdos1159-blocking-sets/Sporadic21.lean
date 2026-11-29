import CapFive

/-! The sporadic 21-point blocker of Blokhuis, Brouwer and Wilbrink,
*Blocking sets in PG(2,p) for small p, and partial spreads in PG(3,7)*,
Advances in Geometry (2003), §5.3. Every point and line is represented by
its first-nonzero-coordinate-one triple over F₁₃. -/
namespace PG13Certificates.Sporadic

def S : List Triple := [
  (0,0,1),
  (0,1,1),
  (0,1,3),
  (0,1,9),
  (1,0,0),
  (1,0,4),
  (1,0,10),
  (1,0,12),
  (1,1,0),
  (1,2,0),
  (1,3,0),
  (1,4,0),
  (1,4,1),
  (1,4,3),
  (1,4,9),
  (1,6,2),
  (1,6,5),
  (1,6,6),
  (1,11,7),
  (1,11,8),
  (1,11,11)]

def hom (p : Triple) := normalize p.1 p.2.1 (3*p.2.2)
def tri (p : Triple) := normalize (p.1+7*p.2.1) (3*p.2.1) (9*p.2.2)
def irr (p : Triple) := normalize (p.1+2*p.2.1) (11*p.1+p.2.1+11*p.2.2)
  (8*p.1+6*p.2.1+11*p.2.2)

/-- The matrix action preserves the set and its third iterate fixes every point of
the plane. The fixed-point counts below are all strictly less than 183, proving
that each permutation has order exactly three. -/
def actionCertificate (g : Triple → Triple) (fixedPoints : Nat) : Bool :=
  invariant g S && plane.all (fun p => g (g (g p)) == p) &&
    (plane.filter fun p => g p == p).length == fixedPoints

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem blocking : certifies S hom 21 [126,36,0,9,12] = true := by decide
theorem homology : actionCertificate hom 15 = true := by decide
theorem split : actionCertificate tri 3 = true := by decide
theorem singer : actionCertificate irr 0 = true := by decide

#print axioms blocking
#print axioms homology
#print axioms split
#print axioms singer
end PG13Certificates.Sporadic
