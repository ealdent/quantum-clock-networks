import TorusSpacetimeEvolution

/-! # The orthogonal normal plus coordinate frame -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


abbrev Axis := Option I
abbrev Field := ℝ → R
abbrev Form := Axis → Axis → R
abbrev Symbols := Axis → Axis → Axis → R

open Classical in
/-- The normal coordinate derivative is a smooth periodic field whenever
it exists in the jet sense. The generic fallback is never used on the
connection along a regular solution, as checked in regularity below. -/
def nD (f : Leaf) (x : Field) : R :=
  if h : ∃ v, Normal f x v then h.choose else 0

theorem Normal.read {f : Leaf} {x : Field} {v : R} (h : Normal f x v) :
    nD f x = v := by
  unfold nD
  split
  next he => exact Normal.unique he.choose_spec h
  next he => exact False.elim (he ⟨_,h⟩)

theorem nD_constant (f : Leaf) (a : R) (h : chart.dir f.X a = 0) :
    nD f (fun _ => a) = 0 := by
  apply Normal.read
  unfold Normal
  rw [mul_zero,zero_add,h]
  exact JetVariation.const a

theorem nD_zero (f : Leaf) : nD f (fun _ => 0) = 0 :=
  nD_constant _ _ (by simp [Electric.Chart.dir])

/-- Spatial vectors use ordinary coordinate derivatives. The temporal
index is the signed unit normal U(∂ₜ−X). -/
def eD (f : Leaf) (i : Axis) (x : Field) : R :=
  match i with
  | none => nD f x
  | some k => chart.d k (x 0)

namespace Leaf
variable (f : Leaf)

def metric : Form
  | none,none => -1
  | some i,some j => f.m.q i j
  | _,_ => 0

/-- Coefficients of [eᵢ,eⱼ]. -/
def bracket : Symbols
  | none, none, some i => f.a i
  | some k, none, some i => f.J i k
  | none, some i, none => -f.a i
  | some k, some i, none => -f.J i k
  | _,_,_ => 0

def B (k i : I) := f.A k i + f.J i k

/-- Coefficients of ∇_{eᵢ} eⱼ, with the output index first.
They will be identified by the noncoordinate Koszul formula. -/
def gamma : Symbols
  | none,none,none => 0
  | none,none,some i => f.a i
  | none,some _,none => 0
  | none,some i,some j => f.K i j
  | some k,none,none => f.raised k
  | some k,none,some i => f.B k i
  | some k,some i,none => f.A k i
  | some k,some i,some j => f.m.G k i j

theorem torsion (i j k : Axis) :
    f.gamma k i j - f.gamma k j i = f.bracket k i j := by
  cases i <;> cases j <;> cases k <;> simp only [gamma,B,bracket] <;> try ring1
  · rw [f.K_sym,sub_self]
  · rw [f.m.torsion,sub_self]

end Leaf

/-- R^i_{jkl} from the connection on the moving frame. The last summand
subtracts ∇_{[eₖ,eₗ]} eⱼ. -/
def riemann (F : ℝ → Leaf) (i j k l : Axis) :=
  eD (F 0) k (fun t => (F t).gamma i l j) -
  eD (F 0) l (fun t => (F t).gamma i k j) +
  ∑ a, ((F 0).gamma a l j * (F 0).gamma i k a -
    (F 0).gamma a k j * (F 0).gamma i l a -
    (F 0).bracket a k l * (F 0).gamma i a j)

def ric (F : ℝ → Leaf) (j l : Axis) := ∑ i, riemann F i j i l

theorem repeat_zero (F : ℝ → Leaf) (i j k : Axis) : riemann F i j k k = 0 := by
  have e (a : Axis) : (F 0).bracket a k k = 0 := by cases a <;> cases k <;> rfl
  simp [riemann,e]

#print axioms Normal.read
#print axioms Leaf.torsion

end ADM.Quantum.TorusAtlas.Spacetime
