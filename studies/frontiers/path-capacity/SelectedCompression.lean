import Frontiers.path_capacity.extensions.SelectedIsometry

/-! The isometry preserves the whole pure signal path. A two-level preparation extends to every clock with the same two occupied energy blocks. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

namespace Doublet
variable (C : Clock d) (e : Fin 2 ≃ C.active)

theorem lift_vector (s : ℝ) : embed C e *ᵥ (small C e).vector s = C.vector s := by
  let v (j : Fin 2) := wave ((e j).val*s)
  have m : (Matrix.diagonal (fun j => (amp C e j)⁻¹)) *ᵥ (small C e).vector s = v := by
    funext j
    rw [mulVec_diagonal]
    change (amp C e j)⁻¹ * (amp C e j * v j) = _
    rw [inv_mul_cancel_left₀ (nonzero C e j)]
  rw [embed,← mulVec_mulVec,m]
  funext i
  simp only [mulVec,dotProduct,columns,submatrix_apply,id_eq,Clock.columns,Matrix.of_apply]
  rcases (C.pos i).eq_or_lt with a|a
  · simp [← a,Clock.vector]
  let j := e.symm ⟨C.energy i,C.occupied a⟩
  have u : (e j).val = C.energy i := congrArg Subtype.val (e.apply_symm_apply _)
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [v,u,Clock.vector]
  intro k _ n
  have t : C.energy i ≠ (e k).val := fun h => n (e.injective (Subtype.ext (h.symm.trans u.symm)))
  simp [t]

theorem ray (C : Clock d) (t : Interval) :
    C.source.state t = vecMulVec (C.vector t.val) (star (C.vector t.val)) := by
  ext i j
  rw [C.cell]
  simp only [vecMulVec_apply,Pi.star_apply,Clock.vector,star_mul',sub_mul,← wave_difference]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

theorem lift_state (t : Interval) :
    embed C e * (small C e).source.state t * (embed C e)ᴴ = C.source.state t := by
  rw [ray,ray,mul_vecMulVec,vecMulVec_mul,vecMul_conjTranspose,star_star,lift_vector]

theorem filter {x r : ℝ} (a : (e 1).val - (e 0).val = 2*x) (p : 0 ≤ r)
    (h : 0 ≤ x) (v : x ≤ π/2) (k : r*(1+cos x) ≤ 1) : possibleAt C balanced r := by
  have t : (1-r • frame (small C e)).PosSemidef := by
    rw [decompose (small C e) a r]
    exact (PosSemidef.one.smul (sub_nonneg.mpr k)).add
      ((posSemidef_vecMulVec_self_star _).smul (mul_nonneg p
        (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],v⟩)))
  have m : (1-r • frame (small C e)).submatrix e.symm e.symm =
      1-r • screen C balanced Set.univ := by
    ext i j
    simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      e.symm.injective.eq_iff,frame,Matrix.of_apply,small,e.apply_symm_apply,cell]
  have u := t.submatrix e.symm
  rw [m] at u
  exact filter_iff.mpr ⟨p,u⟩

end Doublet

end
end ChosenDate
