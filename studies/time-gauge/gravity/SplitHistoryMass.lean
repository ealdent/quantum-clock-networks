import SplitHistoryState

/-! # Participation of the occupied energies and the conjugate clock action -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {U : ℝ → Slice.Pair.Op H}

namespace Device
variable (D : Device A) {x y : H}

theorem overlap (hs : A.toLinearMap.IsSymmetric) (x : H) (i : Fin D.m) :
    ⟪D.encode x i,x⟫_ℂ = ((‖D.P i x‖^2:ℝ):ℂ) := by
  rw [D.encode_apply,D.pair hs,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow,RCLike.ofReal_eq_complex_ofReal]

theorem mass (hs : A.toLinearMap.IsSymmetric) (x : H) :
    ∑ i, ‖D.P i x‖^2 = ‖x‖^2 := by
  simpa only [tsum_fintype,D.encode_apply,D.iso_norm hs] using (state_hasSum (D.encode x)).tsum_eq

theorem positive (hs : A.toLinearMap.IsSymmetric) (hx : ‖x‖ = 1) : 0 < D.m := by
  by_contra! he
  haveI : IsEmpty (Fin D.m) := ⟨fun i => by have h := i.isLt; omega⟩
  have hz := D.mass hs x
  simp [hx] at hz

theorem participation (hs : A.toLinearMap.IsSymmetric) (x : H) :
    ‖slice (D.encode x) x‖^2 = ∑ i, (‖D.P i x‖^2)^2 := by
  rw [← (slice_hasSum (D.encode x) x).tsum_eq,tsum_fintype]
  apply sum_congr rfl
  intro i _
  rw [D.overlap hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
/-- The energy operator on the physical clock has entries -E. This is
its negative in the conjugate coordinates of a slice. -/
def signed (x : ℓ²(Fin D.m,ℂ)) : ℓ²(Fin D.m,ℂ) :=
  stateOfFamily (fun i => (D.E i:ℂ) * x i) (hasSum_fintype _).summable

theorem signed_symmetric (x y : ℓ²(Fin D.m,ℂ)) :
    ⟪D.signed x,y⟫_ℂ = ⟪x,D.signed y⟫_ℂ := by
  simp only [lp.inner_eq_tsum,tsum_fintype,signed,stateOfFamily_apply,RCLike.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [map_mul,Complex.conj_ofReal]
  ring


theorem intertwines (hs : A.toLinearMap.IsSymmetric) (x y : H) :
    slice (D.encode x) (A y) = D.signed (slice (D.encode x) y) := by
  refine lp.ext (funext fun i => ?_)
  have e : ⟪A (D.P i x),y⟫_ℂ = ⟪D.P i x,A y⟫_ℂ := hs _ _
  simp only [slice_apply,encode_apply,signed,stateOfFamily_apply]
  rw [←e,D.eigen,inner_smul_left,Complex.conj_ofReal]

end Device

#print axioms Device.overlap
#print axioms Device.mass
#print axioms Device.positive
#print axioms Device.participation
#print axioms Device.signed
#print axioms Device.signed_symmetric
#print axioms Device.intertwines

end ADM.Split.Clock
