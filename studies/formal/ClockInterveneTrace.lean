import Formal.ClockInterveneCenter
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A rank bound on a matrix of shifted amplitudes gives a linear witness, independent of which outside spectrum a stationary source uses. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
/-- The squared trace of a complex matrix is at most the dimension
of a subspace containing its columns times the sum of squared entries. -/
theorem trace_bound [Fintype A] (S : Submodule ℂ (EuclideanSpace ℂ A))
    (v : A → S) :
    ‖∑ i, (v i).val i‖^2 ≤ (Module.finrank ℂ S : ℝ) *
      ∑ j, ∑ i, ‖(v j).val i‖^2 := by
  let b := stdOrthonormalBasis ℂ S
  let p (x : A × Fin (Module.finrank ℂ S)) := (b x.2).val x.1
  let q (x : A × Fin (Module.finrank ℂ S)) := b.repr (v x.1) x.2
  have ht : ∑ i, (v i).val i = ∑ x, p x * q x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    let L := (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : A => ℂ) i).comp S.subtype
    have z := congrArg L (b.sum_repr (v i))
    rw [map_sum] at z
    simp only [map_smul,smul_eq_mul] at z
    rw [show (v i).val i = L (v i) from rfl, ← z]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hp : ∑ x, ‖p x‖^2 = (Module.finrank ℂ S : ℝ) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [p,← EuclideanSpace.norm_sq_eq, Submodule.norm_coe,b.norm_eq_one]
    simp
  have hq : ∑ x, ‖q x‖^2 = ∑ j, ∑ i, ‖(v j).val i‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [q,← EuclideanSpace.norm_sq_eq,LinearIsometryEquiv.norm_map,
      Submodule.norm_coe]
  rw [ht,← hp,← hq]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖p x‖) (fun x => ‖q x‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using norm_sum_le univ (fun x => p x * q x)

theorem amplitude_bound [Fintype B] (z c : B → ℂ) (m : ℕ) :
    (m:ℝ)^2 * ‖signal z c univ m‖^2 ≤ (Fintype.card (Set.range z) : ℝ) *
      ∑ j : Fin m, ∑ i : Fin m, ‖signal z c univ (m-j.val+i.val)‖^2 := by
  let basisRow (s : Set.range z) := WithLp.toLp 2 (fun i : Fin m => s.val ^ i.val)
  let x (b : B) := basisRow ⟨z b,Set.mem_range_self b⟩
  let S := Submodule.span ℂ (Set.range basisRow)
  let col (j : Fin m) := ∑ b, (c b * z b ^ (m-j.val)) • x b
  have mem (j : Fin m) : col j ∈ S :=
    S.sum_mem fun b _ => S.smul_mem _ (Submodule.subset_span
      (Set.mem_range_self (⟨z b,Set.mem_range_self b⟩ : Set.range z)))
  let v (j : Fin m) : S := ⟨col j,mem j⟩
  have el (j i : Fin m) : (v j).val i = signal z c univ (m-j.val+i.val) := by
    let L := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin m => ℂ) i
    change L (col j) = _
    unfold col
    simp only [map_sum,map_smul,smul_eq_mul,signal,pow_add,← mul_assoc]
    rfl
  have e (i : Fin m) : (v i).val i = signal z c univ m := by
    rw [el,Nat.sub_add_cancel i.isLt.le]
  have u := trace_bound S v
  have diag : ∑ i, (v i).val i = (m:ℂ)*signal z c univ m := by
    simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [diag,norm_mul,Complex.norm_natCast,mul_pow] at u
  simp only [el] at u
  refine u.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Nat.cast_le.mpr (finrank_range_le_card basisRow (R := ℂ))

end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
