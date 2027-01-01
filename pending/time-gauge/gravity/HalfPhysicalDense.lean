import HalfPhysicalBound

/-!
# Even a single nonzero Gaussian field has dense polynomial range

Split off the part of a cylinder polynomial independent of one
normalized direction. The preceding estimates approximate it by
multiples of that field without multiplying a norm limit by an
unbounded operator.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 870000

theorem Axis.split {f : R} (hf : B f f = 1) (p : P) :
    ∃ r s, d f r = 0 ∧ p = r + field f * s := by
  induction p using polys_induction with
  | constant z => exact ⟨lit z,0,d_lit _ _,by rw [mul_zero,add_zero]⟩
  | add p q ih ik =>
    obtain ⟨r,s,hr,h⟩ := ih
    obtain ⟨u,v,hu,k⟩ := ik
    exact ⟨r+u,s+v,by rw [map_add,hr,hu,zero_add],by rw [h,k,mul_add]; abel⟩
  | step g p ih =>
    obtain ⟨r,s,hr,h⟩ := ih
    refine ⟨field g * r - B g f • (field f * r), field g * s + B g f • r,?_,?_⟩
    · rw [map_sub,d_step,map_smul,d_step,hf,hr,mul_zero,mul_zero,add_zero,add_zero,one_smul,sub_self]
    · rw [h,mul_add,mul_add,mul_smul_comm]
      ring

theorem Axis.dense_unit {f : R} (hf : B f f = 1) :
    DenseRange (fun p : P => embed (field f * p)) := by
  intro x
  refine closure_minimal (s := Set.range embed) ?_ isClosed_closure (embed_dense x)
  rintro _ ⟨p,rfl⟩
  obtain ⟨r,s,hr,h⟩ := Axis.split hf p
  rw [h,map_add]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (4*‖embed r‖^4 / ε^4)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨q,hq⟩ := Axis.approximation hf hr (show 0 < n by exact_mod_cast hn')
  refine ⟨_,⟨q+s,rfl⟩,?_⟩
  dsimp only
  rw [mul_add,map_add,dist_add_right,dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 4 hε.le
    (lt_of_mul_lt_mul_left (hq.trans_lt ((div_lt_iff₀ (by positivity)).mp hn)) hn'.le)

theorem dense_field {f : R} (hf : f ≠ 0) :
    DenseRange (fun p : P => embed (field f * p)) := by
  let r := (Real.sqrt (avg (f^2)))⁻¹
  have hp := Weight.lapse_square_pos hf
  have e : B (r • f) (r • f) = 1 := by
    rw [B_smul,B_symm _ f,B_smul,B,← pow_two,← mul_assoc,← pow_two,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,show r^2 = (avg (f^2))⁻¹
        from (inv_pow _ _).trans (congrArg Inv.inv (Real.sq_sqrt hp.le)),
      inv_mul_cancel₀ hp.ne',Complex.ofReal_one]
  intro x
  refine closure_mono ?_ (Axis.dense_unit e x)
  rintro _ ⟨p,rfl⟩
  refine ⟨(r:ℂ) • p,?_⟩
  dsimp only
  rw [field_smul,smul_mul_assoc,mul_smul_comm]

theorem weak_zero {f : R} (hf : f ≠ 0) {v : Space}
    (h : ∀ p : P, ⟪v,embed (field f * p)⟫_ℂ = 0) : v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact (dense_field hf).induction_on (p := fun y => ⟪v,y⟫_ℂ = 0) v
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) h

theorem continuous_zero {f : R} (hf : f ≠ 0) {T : Space → ℂ} (ht : Continuous T)
    (h : ∀ p : P, T (embed (field f * p)) = 0) : ∀ x, T x = 0 :=
  fun x => (dense_field hf).induction_on (p := fun y => T y = 0) x
    (isClosed_eq ht continuous_const) h

#print axioms Axis.split
#print axioms Axis.dense_unit
#print axioms dense_field
#print axioms weak_zero
#print axioms continuous_zero
end ADM.Quantum.HalfFock
