/- A closed integer-amplitude verification. The three columns v0, v1, v2
   represent the density operator sum |v><v| / 200 in the note.
   A complex entry is its pair of real and imaginary integers. -/
import Std
namespace FourSymbols
abbrev Z := Int × Int
abbrev Vec := Z × Z × Z
abbrev Word := Fin 4 → Vec

def scale (k : Int) (u : Z) : Z := (k*u.1,k*u.2)
def plus (u v : Z) : Z := (u.1+v.1,u.2+v.2)
def inner (u v : Z) : Z := (u.1*v.1+u.2*v.2,u.1*v.2-u.2*v.1)
def dot (u v : Vec) : Z :=
  plus (inner u.1 v.1) (plus (inner u.2.1 v.2.1) (inner u.2.2 v.2.2))
def add (u v : Vec) : Vec := (plus u.1 v.1,plus u.2.1 v.2.1,plus u.2.2 v.2.2)
def mult (k : Int) (u : Vec) : Vec :=
  (scale k u.1,scale k u.2.1,scale k u.2.2)
def zero : Vec := ((0,0),(0,0),(0,0))

def J (u : Vec) : Vec :=
  (scale 4 u.2.1,plus (scale 4 u.1) (scale 3 u.2.2),scale 3 u.2.1)
def S (u : Word) : Word
  | 0 => mult (-1) (u 0)
  | 1 => mult (-1) (u 3)
  | 2 => u 2
  | 3 => mult (-1) (u 1)
def K (u : Word) (i : Fin 4) := add (J (u i)) (mult 5 (S u i))

def v0 : Word
  | 0 => ((4,0),(5,0),(3,0))
  | _ => zero
def v1 : Word
  | 2 => ((4,0),(-5,0),(3,0))
  | _ => zero
def v2 : Word
  | 1 => ((4,0),(0,5),(3,0))
  | 3 => ((0,4),(5,0),(0,3))
  | _ => zero

theorem stationary : ∀ i, K v0 i = zero ∧ K v1 i = zero ∧ K v2 i = zero := by
  decide +kernel

def memory (i j : Fin 4) : Z :=
  plus (dot (v0 i) (v0 j)) (plus (dot (v1 i) (v1 j)) (dot (v2 i) (v2 j)))

theorem mixed : ∀ i j, memory i j = (if i=j then (50,0) else (0,0)) := by
  decide +kernel

def weight (v : Vec) : Int := (dot v v).1
def norm (u : Word) : Int := weight (u 0)+weight (u 1)+weight (u 2)+weight (u 3)
def select (u : Word) (k : Fin 4) : Word := fun i => if i=k then u i else zero
/-- On the F,B plane this is 10 P. -/
def project10 (u : Word) : Word := fun i =>
  add (mult 5 (u i)) (mult (-1) (J (S u i)))
def retained (u : Word) (k : Fin 4) := norm (project10 (select u k))
def total (k : Fin 4) := retained v0 k + retained v1 k + retained v2 k

set_option maxRecDepth 10000 in
theorem retention : total 0=5000 ∧ total 1=2500 ∧ total 2=5000 ∧ total 3=2500 := by
  decide +kernel

/-- Contributions to the reduced conditional states with denominator
    50. The inaccessible mass kills A-B and A-C, but does not kill B-C. -/
def column (i : Fin 4) := add (v0 i) (add (v1 i) (v2 i))
def xy (i : Fin 4) : Z := inner (column i).2.2 (column i).2.1

theorem population : ∀ i, inner (column i).1 (column i).1 = (16,0) ∧
    inner (column i).2.1 (column i).2.1 = (25,0) ∧
    inner (column i).2.2 (column i).2.2 = (9,0) ∧
    ((v0 i = zero ∧ v1 i = zero) ∨ (v0 i = zero ∧ v2 i = zero) ∨
     (v1 i = zero ∧ v2 i = zero)) := by decide +kernel

def overlap2500 (i j : Fin 4) := 16*16+25*25+9*9+2*(inner (xy i) (xy j)).1

theorem geometry : ∀ i j, overlap2500 i j =
    if i=j then 1412 else if i.val%2=j.val%2 then 512 else 962 := by
  decide +kernel

/-- A renaming that leaves all the overlap data invariant. -/
def Sym (p : Fin 4 → Fin 4) : Prop :=
  (∀ i, p (p i) = i) ∧ (∀ i j, overlap2500 (p i) (p j) = overlap2500 i j)

def opposite (i : Fin 4) : Fin 4 := ⟨(i.val + 2) % 4, by omega⟩
def mirror (i j : Fin 4) : Fin 4 :=
  if j.val % 2 = i.val % 2 then j else opposite j

/-- A first symbol inferred solely from the unmarked table would be
    fixed by every data-preserving renaming, even just involutions. -/
theorem no_first : ¬ ∃ i, ∀ p, Sym p → p i = i := by
  have sym : Sym opposite := by unfold Sym; decide +kernel
  have moves : ∀ i, opposite i ≠ i := by decide +kernel
  rintro ⟨i, h⟩
  exact moves i (h opposite sym)

/-- Even marking a current symbol does not select one adjacent symbol
    as its successor by any rule invariant under renaming. -/
theorem no_successor (i : Fin 4) :
    ¬ ∃ j, overlap2500 i j = 962 ∧ ∀ p, Sym p → p i = i → p j = j := by
  have sym : ∀ k, Sym (mirror k) := by unfold Sym; decide +kernel
  have fixes : ∀ k, mirror k k = k := by decide +kernel
  have moves : ∀ k l, overlap2500 k l = 962 → mirror k l ≠ l := by decide +kernel
  rintro ⟨j, edge, h⟩
  exact moves i j edge (h (mirror i) (sym i) (fixes i))

#print axioms stationary
#print axioms mixed
#print axioms retention
#print axioms population
#print axioms geometry
#print axioms no_first
#print axioms no_successor
end FourSymbols
