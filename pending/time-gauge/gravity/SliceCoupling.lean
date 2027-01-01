import SliceCouplingNormal
import SliceLandau

/-! # Rigidity of bounded couplings from the separated-site symbol equations -/
noncomputable section
namespace ADM.Slice.Coupling
open Module Symbol
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000
open Pair Filter

section Algebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {A B S T : R} {m n : ℝ}

/-- The difference B−nA commutes with T. Taking its commutator with
S therefore still commutes with T, but the first matching law makes
this commutator exactly (m−n)[A,S]. -/
theorem two_values (hs : Matches A B m S) (ht : Matches A B n T)
    (hst : Commute S T) (hm : m ≠ n) : Commute (A*S - S*A) T := by
  have h := Matches.iff_commute.mp ht
  have hc := (h.mul_left hst).sub_left (hst.mul_left h)
  have he : (B - n • A) * S - S * (B - n • A) = (m-n) • (A*S - S*A) := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sub_smul,← hs,smul_sub]
    abel
  rw [he] at hc
  have h' := hc.smul_left (m-n)⁻¹
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr hm)] at h'

theorem off_diagonal {Q : X → R} {B : Channel → R} {x y : X}
    (hm : ∀ x k, Matches A (B k) (pulse k x) (Q x))
    (hxy : Separated x y) (hc : Commute (Q x) (Q y)) :
    Commute (A*Q x - Q x*A) (Q y) := by
  obtain ⟨k,hk⟩ := independent hxy
  have hd : pulse k y ≠ pulse k x := by simpa [det,sub_eq_zero] using hk
  exact two_values (hm x k) (hm y k) hc hd.symm

end Algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : X → Op E} {A : Op E} {B : Channel → Op E}

/-- A single separated approach is enough, even for a field that is
discontinuous in the other directions. -/
theorem rigid_limit {ι : Type*} {l : Filter ι} [l.NeBot] {x : X} {y : ι → X}
    (hm : ∀ x k, Matches A (B k) (pulse k x) (Q x))
    (hc : ∀ᶠ i in l, Separated x (y i) ∧ Commute (Q x) (Q (y i)))
    (hs : IsSelfAdjoint (Q x))
    (ht : ∀ v : E, Tendsto (fun i => Q (y i) v) l (𝓝 (Q x v))) :
    Commute A (Q x) ∧ ∀ k, Commute (B k) (Q x) := by
  let D := A * Q x - Q x * A
  have he : Commute (Q x) D := by
    change Q x * D = D * Q x
    ext v
    refine tendsto_nhds_unique_of_eventuallyEq (ht (D v))
      (D.continuous.continuousAt.tendsto.comp (ht v)) ?_
    filter_upwards [hc] with i hi
    exact DFunLike.congr_fun (off_diagonal hm hi.1 hi.2).symm.eq v
  have hA : Commute A (Q x) := sub_eq_zero.mp (landau_zero A hs he)
  exact ⟨hA,fun k => (hm x k).commute hA⟩

/-- Only the measured point needs to be self-adjoint and strongly
continuous. There is no continuity hypothesis on the corrections. -/
theorem rigid_at {x : X}
    (hm : ∀ x k, Matches A (B k) (pulse k x) (Q x))
    (hc : ∀ y, Separated x y → Commute (Q x) (Q y))
    (hs : IsSelfAdjoint (Q x))
    (ht : ∀ v : E, ContinuousAt (fun y => Q y v) x) :
    Commute A (Q x) ∧ ∀ k, Commute (B k) (Q x) := by
  have he : Commute (A * Q x - Q x * A) (Q x) :=
    Symbol.extend (x:=x) ht (fun y hy => (off_diagonal hm hy (hc y hy)).eq)
  have hA : Commute A (Q x) := sub_eq_zero.mp (landau_zero A hs he.symm)
  exact ⟨hA,fun k => (hm x k).commute hA⟩

theorem rigid (hm : ∀ x k, Matches A (B k) (pulse k x) (Q x))
    (hc : ∀ x y, Separated x y → Commute (Q x) (Q y))
    (hs : ∀ x, IsSelfAdjoint (Q x))
    (ht : ∀ x v, ContinuousAt (fun y => Q y v) x) (x : X) :
    Commute A (Q x) ∧ ∀ k, Commute (B k) (Q x) :=
  rigid_at hm (hc x) (hs x) (ht x)

/-- Any additional lapse whose mixed symbol matches the unit one is
covered. It need not belong to the chosen six separating tests. -/
theorem rigid_extra {C : Op E} {m : ℝ} {x : X}
    (hm : ∀ x k, Matches A (B k) (pulse k x) (Q x))
    (hc : ∀ x y, Separated x y → Commute (Q x) (Q y))
    (hs : ∀ x, IsSelfAdjoint (Q x))
    (ht : ∀ x v, ContinuousAt (fun y => Q y v) x)
    (he : Matches A C m (Q x)) : Commute C (Q x) :=
  he.commute (rigid hm hc hs ht x).1

#print axioms two_values
#print axioms off_diagonal
#print axioms rigid_limit
#print axioms rigid_at
#print axioms rigid
#print axioms rigid_extra
end ADM.Slice.Coupling
