import SplitOperator
import SplitUniqueness
import ADMQuantumAlgebra

/-! # Point splitting of the Einstein-scalar generator

The ADM kinetic map acts at the second point before the two points
coincide. The contracted kernel represents the full Hessian on disjoint
tests, and is determined by the full Hessian modulo contact terms.
The limit is pointwise in the wave and in the configuration.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

variable (N : R) (z : Q) (F : Poly L)

private theorem kinetic_scale {S : Type} [CommRing S] [Algebra ℝ S]
    {C : Chart S} (m : Metric C) (n s : S) (p : J → S) :
    pack (Symbol.A m n (unpack fun j => s * p j)) =
      fun j => s * pack (Symbol.A m n (unpack p)) j := by
  have e : unpack (fun j => s * p j) = s • unpack p := rfl
  rw [e, Symbol.A_smul]
  funext i
  cases i <;> rfl

theorem kernel_multiplier (s : R) (p : Fields J) :
    (kernel N).A z (Contact.fieldMult J s p) = Contact.fieldMult J s ((kernel N).A z p) := by
  rw [kernel_A, kernel_A]
  exact kinetic_scale (g z) N s p

/-- Matrix element of the actual local ADM kinetic tensor at y. -/
def symbolEntry (y : Point) (i j : J) :=
  eval y ((kernel N).A z (Pi.single j 1) i)

theorem kinetic_pointwise (p : Fields J) (y : Point) (i : J) :
    eval y ((kernel N).A z p i) = ∑ j, symbolEntry N z y i j * eval y (p j) := by
  have e : p = ∑ j, Contact.fieldMult J (p j) (Pi.single j 1) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne (Ne.symm ha)]
    · simp
  conv_lhs => rw [e]
  simp only [map_sum, Finset.sum_apply, kernel_multiplier, Contact.fieldMult_apply,
    map_mul, symbolEntry, mul_comm]

theorem split_density (d x : Point) (i : J) :
    eval x (region.splitField z (kernel N) F d i) =
      ∑ j, symbolEntry N z (x+d) i j * region.mixedKernel z F x i (x+d) j :=
  by
    rw [Region.splitField_eval]
    simp only [Region.mixedKernel]
    exact kinetic_pointwise N z (region.mixedRow z F x i) (x+d) i

def contractedRow (x : Point) (i : J) := (kernel N).A z (region.mixedRow z F x i)

theorem contracted_represents :
    Region.Represents ((region.calculus.mixed z F).comp ((kernel N).A z))
      (contractedRow N z F) := by
  intro x i v
  rw [contractedRow, show ∀ a b : Fields J, Wheeler.pairing a b = Wheeler.pairing b a from
    fun a b => by simp only [pairing_def, mul_comm], (kernel N).sym, Region.row_action]
  rfl

private theorem kernel_local (s : R) :
    Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) ((kernel N).A z) :=
  Contact.Local.commutes (LinearMap.ext (kernel_multiplier N z s))

/-- Disjoint support of input and test removes the contact term from
the actual second variation, including the symbol in its second slot. -/
theorem split_separated {v w : Fields J} (h : Separated v w) :
    Wheeler.pairing (region.calculus.secondMap z F ((kernel N).A z v)) w =
      Wheeler.pairing (region.calculus.mixed z F ((kernel N).A z v)) w := by
  have e : Separated ((kernel N).A z v) w := by
    intro i j
    have hv : Contact.fieldMult J (w j) v = 0 := by
      funext a
      rw [Contact.fieldMult_apply, mul_comm, h a j, Pi.zero_apply]
    have r := kernel_multiplier N z (w j) v
    rw [hv, map_zero] at r
    rw [mul_comm]
    exact congrFun r.symm i
  exact region.second_separated z F e

/-- Characterize the contracted row without choosing a presentation
of the Hessian as a sum of rank-one maps. -/
theorem contracted_unique {T : Module.End ℝ (Fields J)} {K : Point → J → Fields J}
    (hk : Region.Represents T K)
    (hl : Contact.Local (Contact.fieldMult J (sn 0)) (Contact.fieldMult J (sn 0))
      ((region.calculus.secondMap z F).comp ((kernel N).A z) - T)) :
    K = contractedRow N z F := by
  let A := (kernel N).A z
  have hr : Region.Represents (T - (region.calculus.mixed z F).comp A)
      (K - contractedRow N z F) := by
    intro x i v
    simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply, hk x i v,
      contracted_represents N z F x i v]
    rfl
  have hd : Contact.Local (Contact.fieldMult J (sn 0)) (Contact.fieldMult J (sn 0))
      ((region.calculus.diagonal z F).comp A) :=
    (region.locality.local_diagonal z F).comp (kernel_local N z _)
  have ht : Contact.Local (Contact.fieldMult J (sn 0)) (Contact.fieldMult J (sn 0))
      (T - (region.calculus.mixed z F).comp A) := by
    rw [show T - (region.calculus.mixed z F).comp A =
        (region.calculus.diagonal z F).comp A - ((region.calculus.secondMap z F).comp A - T) by
          rw [Calculus.secondMap, LinearMap.add_comp]
          abel]
    exact hd.sub hl
  exact sub_eq_zero.mp (Region.regular_local_zero hr ht).1

variable (u : Interaction) (Λ : ℝ)

/-- At nonzero separation this is a functional at z. Its codomain is ℂ. -/
def splitNormal (d : Point) : Wave →ₗ[ℂ] ℂ :=
  region.splitOperator z (kernel N) (potentialDensity u Λ N) d

theorem splitNormal_limit (ψ : Wave) :
    Tendsto (fun d => splitNormal N z u Λ d ψ) (𝓝[≠] (0 : Point)) (𝓝 ((H u Λ N ψ).val z)) :=
  region.splitOperator_limit z (kernel N) (potentialDensity u Λ N) ψ

theorem splitNormal_path {α : Type} {l : Filter α} (d : α → Point)
    (hd : Tendsto d l (𝓝[≠] (0 : Point))) (ψ : Wave) :
    (∀ᶠ t in l, ∀ x : Point, Distinct x (x + d t)) ∧
    Tendsto (fun t => splitNormal N z u Λ (d t) ψ) l (𝓝 ((H u Λ N ψ).val z)) :=
  ⟨hd.eventually distinct_near, (splitNormal_limit N z u Λ ψ).comp hd⟩

theorem splitNormal_axis (ψ : Wave) :
    (∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x : Point, Distinct x (x + t • axis 0)) ∧
    Tendsto (fun t : ℝ => splitNormal N z u Λ (t • axis 0) ψ) (𝓝[≠] 0)
      (𝓝 ((H u Λ N ψ).val z)) :=
  splitNormal_path N z u Λ _ (punctured_axis 0) ψ

#print axioms kernel_multiplier
#print axioms kinetic_pointwise
#print axioms split_density
#print axioms contracted_represents
#print axioms split_separated
#print axioms contracted_unique
#print axioms splitNormal_limit
#print axioms splitNormal_path
#print axioms splitNormal_axis
end ADM.Quantum
