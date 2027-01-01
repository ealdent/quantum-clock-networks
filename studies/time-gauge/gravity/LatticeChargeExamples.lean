import LatticeChargeSmooth

/-! # Explicit data passing and failing the translation tests

Data are read only on the sites in the finite set. The two polarizations
can cancel each other even when each separately carries a nonzero charge. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

def sineData : Data := fun i => if i.2.2 = 0 then 1 else 0
def cosineData : Data := fun i => if i.2.2 = 0 then 0 else 1
def counterData : Data := fun i => if i.2.1 = 0 then cosineData i else -cosineData i

theorem standing_charge (S : Finset Site) (x : Data) (a : ℝ) : charge S x (a • x) = 0 := by
  funext j
  apply Finset.sum_eq_zero
  intro i _
  simp only [angular,Pi.smul_apply,smul_eq_mul]
  ring

theorem travelling_charge (i : Site) (j : I) :
    charge {i} sineData cosineData j = (i.1.val j:ℝ) := by
  simp [charge,angular,sineData,cosineData,idx]

theorem travelling_ne (i : Site) : charge {i} sineData cosineData ≠ 0 := by
  intro he
  apply TensorForm.forward_ne i.1.property
  funext j
  have e := congrFun he j
  rwa [travelling_charge,Pi.zero_apply,Int.cast_eq_zero] at e

/-- A single travelling quadrature pair has no smooth completion obeying
even the three constant-shift equations. -/
theorem travelling_obstructed (i : Site) {s c : ℝ} {z : ℝ → Q} {P : ℝ → Fields J}
    (h : Extension s c {i} sineData cosineData z P)
    (d : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j, spatial (z t) (P t) (axisShift j) = 0) : False :=
  travelling_ne i (h.necessary d)

def both (q : Ray) : Finset Site := {(q,0),(q,1)}

theorem balanced (q : Ray) :
    angular (q,0) sineData counterData = 1 ∧ angular (q,1) sineData counterData = -1 ∧
      charge (both q) sineData counterData = 0 := by
  have h₀ : angular (q,0) sineData counterData = 1 := by
    simp [angular,sineData,cosineData,counterData,idx]
  have h₁ : angular (q,1) sineData counterData = -1 := by
    simp [angular,sineData,cosineData,counterData,idx]
  refine ⟨h₀,h₁,?_⟩
  funext j
  simp [charge,both,h₀,h₁]

theorem balanced_nonzero (q : Ray) :
    synth (both q) sineData ≠ 0 ∧ synth (both q) counterData ≠ 0 := by
  have h : (q,0) ∈ both q := by simp [both]
  constructor
  · intro he
    have e := probe _ sineData h 0
    simp [he,idx,sineData] at e
  · intro he
    have e := probe _ counterData h 1
    simp [he,idx,counterData,cosineData] at e

/-- This exact vanishing concerns translations alone. -/
theorem balanced_line (s c : ℝ) (q : Ray) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j : I,
      let z := region.move (rescale s background) (Real.exp s • synth (both q) sineData) t
      spatial z (movedMomentum c z (t • Real.exp (-s) • synth (both q) counterData))
        (axisShift j) = 0 := by
  filter_upwards [line_exact s c (both q) sineData counterData] with t ht j
  simpa only [(balanced q).2.2,Pi.zero_apply,mul_zero] using ht j

#print axioms standing_charge
#print axioms travelling_obstructed
#print axioms balanced
#print axioms balanced_nonzero
#print axioms balanced_line
end ADM.Quantum.LatticeCharge
