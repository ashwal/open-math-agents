import Std
/-! Direct arithmetic for the noncoprime Fano example. -/
namespace FanoCoordinates
def points : List (Nat × Nat × Nat) :=
  [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
def inc (p l : Nat × Nat × Nat) := (p.1*l.1+p.2.1*l.2.1+p.2.2*l.2.2)%2==0
def lineSizes (s : List (Nat × Nat × Nat)) := points.map (fun l=>(s.filter (fun p=>inc p l)).length)
theorem raw : lineSizes [(1,0,0),(0,1,0),(0,0,1)] = [2,2,2,1,1,1,0] ∧
    lineSizes [(1,0,0),(0,1,0),(1,1,0)] = [1,1,3,1,1,1,1] := by decide
end FanoCoordinates
