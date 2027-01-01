import ADMQuantumAlgebra

/-! # Locality of a shift with both lapses supported in a window -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open Contact in
theorem preserves_zero {V : Type} [AddCommGroup V] [Module ℝ V] {u : Module.End ℝ V}
    {s : R} {T : V →ₗ[ℝ] R} (h : Local u (mult s) T) {v : V} (hv : u v = 0) :
    s * T v = 0 := by
  apply eval_ext
  intro x
  rw [map_mul,map_zero]
  by_cases hx : eval x s = 0
  · rw [hx,zero_mul]
  apply mul_eq_zero.mpr
  right
  obtain ⟨n,hn⟩ := h
  induction n generalizing T with
  | zero =>
    change T = 0 at hn
    rw [hn,LinearMap.zero_apply,map_zero]
  | succ n ih =>
    have e := ih (T := Contact.delta u (mult s) T) hn
    simp only [delta_apply,LinearMap.sub_apply,LinearMap.comp_apply,hv,map_zero,zero_sub,
      mult_apply,map_neg,map_mul,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hx

variable {s B : R} (h : s * B = 0) (f : R)

include h in
theorem support_vector (m : Metric chart) (i : I) :
    s * m.metricShift B (B*f) i = 0 := by
  simp only [Metric.metricShift,applyVec,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [mul_left_comm s]
  suffices e : s * Metric.wedge chart B (B*f) k = 0 by rw [e,mul_zero]
  simp only [Metric.wedge,grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,← mul_assoc,
    h,zero_mul,sub_zero]

include h in
theorem support_lie (m : Metric chart) (i j : I) :
    s * lie chart (m.metricShift B (B*f)) m.q i j = 0 := by
  rw [lie,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  have e := support_vector h f m k
  have ed (l : I) : s * chart.d l (m.metricShift B (B*f) k) = 0 :=
    preserves_zero (Contact.Local.d s l) e
  rw [mul_add,mul_add,← mul_assoc,e,zero_mul,mul_left_comm s (m.q k j),ed,mul_zero,
    mul_left_comm s (m.q i k),ed,mul_zero,add_zero,add_zero]

include h in
theorem support_shift (z : Q) :
    Contact.fieldMult J s ((deform B (B*f)).X z) = 0 := by
  funext i
  rw [Contact.fieldMult_apply,deform_X,Pi.zero_apply]
  rcases i with _ | ⟨i,j⟩
  · change s * chart.dir ((g z).metricShift B (B*f)) (phi z) = 0
    rw [Electric.Chart.dir,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [← mul_assoc,support_vector h,zero_mul]
  · exact support_lie h f (g z) i j

include h in
theorem support_factor (z : Q) (a : L) :
    region.calculus.value z ((deform B (B*f)).S (region.constant s * a)) = 0 := by
  rw [(deform B (B*f)).value]
  change pairing (region.mom z (region.constant s * a)) ((deform B (B*f)).X z) = 0
  rw [← region.euler,Region.velocity_mul,Region.velocity_const,
    Region.read_const,zero_mul,zero_add,
    preserves_zero (region.velocity_local z a s) (support_shift h f z),map_zero]

#print axioms preserves_zero
#print axioms support_vector
#print axioms support_lie
#print axioms support_shift
#print axioms support_factor
end ADM.Quantum.Algebraic
