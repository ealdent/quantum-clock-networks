import SliceFluxMove

/-! # The antisymmetric curvature response on a second time graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
def flipIndex : Index ≃ Index where
  toFun i := (i.1,!i.2)
  invFun i := (i.1,!i.2)
  left_inv i := by simp
  right_inv i := by simp

def twist (a : Index → ℝ) (i : Index) : ℝ :=
  (if i.2 then 1 else -1) * ν i ^ 3 * a (i.1,!i.2)

theorem Rapid.twist_rapid {a : Index → ℝ} (h : Rapid a) : Rapid (twist a) := by
  intro n
  refine ((h (n+3)).comp_injective flipIndex.injective).congr fun i => ?_
  have he : ν (flipIndex i) = ν i := rfl
  have hx : flipIndex i = (i.1,!i.2) := rfl
  dsimp only [Function.comp_def]
  rw [twist,he,hx,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (ν_pos i).le _),pow_add]
  split <;> simp <;> ring

def response (h : Spacelike T) (U : R) (F : Data) : Data :=
  build U (extracted h F).twist_rapid

theorem response_read (h : Spacelike T) (U : R) (F : Data) (i : Index) :
    coefficient U i (response h U F) = twist (fun j => coefficient T j F) i :=
  coefficient_build U (extracted h F).twist_rapid i

def flat (s : ℝ) := s • (1:R)
theorem flat_space (s : ℝ) : Spacelike (flat s) := by
  intro x
  simp [mag,normal,flat]

def ZeroAt (F : Data) (x : Point) : Prop :=
  (∀ j k, eval x (F.1 j k) = 0) ∧ (∀ j k, eval x (F.2 j k) = 0)

#print axioms Rapid.twist_rapid
#print axioms response_read
#print axioms flat_space

end ADM.Slice.GraphFlux
