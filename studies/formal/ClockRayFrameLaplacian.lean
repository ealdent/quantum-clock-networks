import Formal.ClockRayFrameObstruction

/-!
A projection-free route from permutation statistics to phase alignment. Multiply the two Gram matrices entrywise by a common mask making the first one a graph Laplacian. Their determinants still agree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

def Normal (f : Y → X → ℂ) := ∀ i, dot (f i) (f i) = 1

def Paired (f g : Y → X → ℂ) :=
  ∀ i j, Complex.normSq (dot (f i) (f j)) = Complex.normSq (dot (g i) (g j))

def loopValue (p : Equiv.Perm Y) (f : Y → X → ℂ) :=
  ∏ i, dot (f (p i)) (f i)

def degree (s : Finset Y) (f : Y → X → ℂ) (i : Y) :=
  if i ∈ s then ∑ j ∈ s, Complex.normSq (dot (f i) (f j)) else 1

def lap (s : Finset Y) (f g : Y → X → ℂ) : Mat Y :=
  fun i j => (if i = j then (degree s f i : ℂ) else 0) -
    (if i ∈ s ∧ j ∈ s then conj (dot (f i) (f j)) * dot (g i) (g j) else 0)

def mask (s : Finset Y) (f : Y → X → ℂ) : Mat Y :=
  fun i j => (if i = j then (degree s f i : ℂ) else 0) -
    (if i ∈ s ∧ j ∈ s then conj (dot (f i) (f j)) else 0)

omit [Fintype Y] in
theorem masked (u : Normal g) (s : Finset Y) (f : Y → X → ℂ) (i j : Y) :
    lap s f g i j = mask s f i j * dot (g i) (g j) := by
  by_cases e : i=j
  · subst j
    simp [lap,mask,u i]
  simp only [lap,mask,e,if_false,sub_mul,zero_mul,ite_mul]

theorem same_det (u : Normal f) (v : Normal g)
    (h : ∀ p, loopValue p f = loopValue p g) (s : Finset Y) :
    (lap s f f).det = (lap s f g).det := by
  rw [Matrix.det_apply,Matrix.det_apply]
  apply sum_congr rfl
  intro p _
  have k : ∏ i, dot (f (p i)) (f i) = ∏ i, dot (g (p i)) (g i) := h p
  simp only [masked u,masked v,prod_mul_distrib,k]

theorem equation (s : Finset Y) (f g : Y → X → ℂ) (c : Y → ℂ) (i : Y) :
    ((lap s f g) *ᵥ c) i = (degree s f i : ℂ) * c i -
      if i ∈ s then ∑ j ∈ s, conj (dot (f i) (f j)) * dot (g i) (g j) * c j else 0 := by
  simp only [Matrix.mulVec,dotProduct,lap,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  by_cases e : i ∈ s <;> simp [e]

end ClockNetwork.RayFrame
