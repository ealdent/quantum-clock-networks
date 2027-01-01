import HJHomogeneous
import WeightLabels
import WeightOrderGeometry

/-! # Variations along a constant-scalar slice of smooth configurations

The first-variation condition on high-weight labels refers to every
metric on this slice. It is preserved by spatial transport and by
contracting two such labels with the kinetic tensor.
-/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight Filter
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

def base (c : ℝ) : Q := flat (constR R c)

def Quiet (B : Set ℝ) (a : L) : Prop :=
  ∀ c ∈ B, ∀ z, phi z = constR R c → region.calculus.value z a = 0

def Level (B : Set ℝ) (a : L) : Prop :=
  ∀ c ∈ B, ∀ z, phi z = constR R c →
    region.calculus.value z a = region.calculus.value (base c) a

def Shape (B : Set ℝ) (a : L) : Prop :=
  ∃ N : R, ∀ c ∈ B, ∀ z, phi z = constR R c →
    region.calculus.value z a = region.calculus.value z (U N)

def Critical (B : Set ℝ) (a : L) : Prop :=
  ∀ c ∈ B, ∀ z, phi z = constR R c → region.calculus.momentum z a = 0

variable {B : Set ℝ} {a b : L} {c : ℝ} {z : Q}

theorem Quiet.level (h : Quiet B a) : Level B a :=
  fun r hr y hy => (h r hr y hy).trans (h r hr _ rfl).symm

theorem Quiet.shape (h : Quiet B a) : Shape B a := by
  refine ⟨0,fun r hr y hy => ?_⟩
  rw [h r hr y hy]
  exact (congrFun (congrArg Subtype.val curvature_zero) y).symm

theorem Critical.quiet (h : Critical B a) (e : Eigen a (3/2)) : Quiet B a := by
  intro r hr y hy
  unfold Eigen at e
  rw [scaleAt_label] at e
  have j := congrFun (congrArg Subtype.val e) y
  change region.calculus.value y (metricDilation.S a) = (3/2:ℝ) * region.calculus.value y a at j
  rw [metricDilation.value,h r hr y hy,map_zero,LinearMap.zero_apply] at j
  linarith

private theorem fixed_scalar (v : Fields J) (hv : v none = 0) (t : ℝ) :
    phi (region.calculus.vary z v t) = phi z := by
  change (region.move z v t).val none = z.val none
  rw [Region.move]
  split
  · change z.val none + t • ((2:ℝ)⁻¹ • (v none + v none)) = _
    rw [hv,zero_add,smul_zero,smul_zero,add_zero]
  · rfl

private theorem spatial_fixed (X : Vec R) (hz : phi z = constR R c) (t : ℝ) :
    phi (region.calculus.vary z ((tangent X).X z) t) = constR R c := by
  refine (fixed_scalar _ ?_ t).trans hz
  rw [tangent_X,hz]
  exact dir_const (C:=chart) X c

theorem Level.shift (h : Level B a) (X : Vec R) : Quiet B ((tangent X).S a) := by
  intro r hr y hy
  rw [(tangent X).value]
  have e := region.calculus.dval y ((tangent X).X y) a
  refine e.unique ((hasDerivAt_const (0:ℝ) (region.calculus.value (base r) a)).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => h r hr _ (spatial_fixed X hy t)

theorem Shape.shift (h : Shape B a) (X : Vec R) : Shape B ((tangent X).S a) := by
  obtain ⟨N,h⟩ := h
  refine ⟨-(chart.dir X N),fun r hr y hy => ?_⟩
  have e : region.calculus.value y ((tangent X).S a) =
      region.calculus.value y ((tangent X).S (U N)) := by
    rw [(tangent X).value,(tangent X).value]
    refine (region.calculus.dval y ((tangent X).X y) a).unique
      ((region.calculus.dval y ((tangent X).X y) (U N)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun t => h r hr _ (spatial_fixed X hy t)
  rw [e,U_shift]
  simp only [U,value_potential,Metric.potential,Metric.H,integral]
  rw [← map_neg]
  congr 1
  ring

theorem Critical.shift (h : Critical B a) (X : Vec R) : Critical B ((tangent X).S a) := by
  intro r hr y hy
  apply region.calculus.separates
  intro v
  rw [(tangent X).diff,h r hr y hy,map_zero,LinearMap.zero_apply,add_zero,region.calculus.symm]
  refine (region.calculus.dmom y ((tangent X).X y) a v).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [h r hr _ (spatial_fixed X hy t),map_zero,LinearMap.zero_apply]

theorem Critical.deform (h : Critical B a) (N M : R) : Quiet B ((Quantum.deform N M).S a) := by
  intro r hr y hy
  rw [(Quantum.deform N M).value,h r hr y hy,map_zero,LinearMap.zero_apply]

theorem Critical.left (h : Critical B a) (N : R) (b : L) : Quiet B (γ N a b) := by
  intro r hr y hy
  rw [γ,((normal (Interaction.const 0) 0 N).sym y).on_atom,h r hr y hy,map_zero,LinearMap.zero_apply]

theorem Critical.right (h : Critical B b) (N : R) (a : L) : Quiet B (γ N a b) := by
  intro r hr y hy
  rw [gamma_symm]
  exact h.left N a r hr y hy

theorem Critical.contract (h : Critical B a) (k : Critical B b) (N : R) :
    Critical B (γ N a b) := by
  intro r hr y hy
  apply region.calculus.separates
  intro v
  rw [γ,(normal (Interaction.const 0) 0 N).diff,h r hr y hy,k r hr y hy]
  simp only [normal,Region.normal_dA,map_zero,LinearMap.zero_apply,add_zero]

#print axioms Critical.quiet
#print axioms Level.shift
#print axioms Shape.shift
#print axioms Critical.shift
#print axioms Critical.deform
#print axioms Critical.contract
end ADM.Quantum.Escape
