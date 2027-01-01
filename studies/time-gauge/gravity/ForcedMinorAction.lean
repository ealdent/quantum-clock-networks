import ForcedMinorBase

/-! # Contraction by the Einstein kinetic map

The trace term of the lapse symbol cancels the trace subtraction of the
three-dimensional kinetic map. The paired sine and cosine gradients then
select a coordinate direction with constant weight.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

variable (m : Metric chart)

private def source (f : R) (T : Tensor R) : Symbol.Field R :=
  ((f*m.v) • ((pair m.b T) • m.b - both m.b T),0)

private theorem source_add (f : R) (T U : Tensor R) :
    source m f (T + U) = source m f T + source m f U := by
  apply Prod.ext
  · funext i j
    simp only [source,pair_add,both_add,Prod.fst_add,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
      smul_eq_mul]
    ring
  · exact (zero_add _).symm

private theorem source_trace (f : R) (T : Tensor R) :
    pair m.q (source m f T).1 = f*m.v*(2*pair m.b T) := by
  simp only [source,pair_mul,pair_sub,m.trace_dim]
  rw [pair_both _ _ _ m.sb,both_act,sym_transpose m.sb,← act_assoc,m.inverse,delta_act,
    pair_comm T]
  ring

private theorem source_lower (f : R) (T : Tensor R) :
    both m.q (source m f T).1 = (f*m.v) • ((pair m.b T) • m.q - T) := by
  simp only [source,both_mul,both_sub,m.lower_inverse,both_cancel _ _ m.reverse]

private theorem source_action (N f : R) (T : Tensor R) :
    Symbol.A m N (source m f T) = ((-(N*f)) • T,0) := by
  rw [Symbol.A_eq]
  apply Prod.ext
  · funext i j
    simp only [Symbol.K,source_lower,source_trace,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    calc
      _ = (m.v*m.w)*(N*f*((1-2*half R)*pair m.b T*m.q i j - T i j)) := by ring
      _ = _ := by rw [m.volume,two_half]; ring
  · simp [source]

theorem principal_action (N a b f : R) :
    Symbol.A m N (principal m a b f) = ((-(N*f)) • crossGrad a b,0) :=
  source_action m N f (crossGrad a b)

private theorem source_contract (N f h : R) (T U : Tensor R) :
    Symbol.contract (source m f T) (Symbol.A m N (source m h U)) =
      N*f*h*m.v*(pair (both m.b T) U - pair m.b T * pair m.b U) := by
  rw [source_action]
  simp only [Symbol.contract,source,pair_mul,scale_pair,sub_pair,zero_mul,add_zero]
  ring

theorem principal_contract (N a b c d f h : R) :
    Symbol.contract (principal m a b f) (Symbol.A m N (principal m c d h)) =
      N*f*h*m.v*(pair (both m.b (crossGrad a b)) (crossGrad c d) -
        pair m.b (crossGrad a b) * pair m.b (crossGrad c d)) :=
  source_contract m N f h _ _

private def twiceAxis (i : I) : Tensor R :=
  fun j k => if j = i then if k = i then 2 else 0 else 0

private theorem axis_sum (i : I) :
    crossGrad (sn i) (sn i) + crossGrad (cs i) (cs i) = twiceAxis i := by
  funext j k
  by_cases hj : j = i
  · by_cases hk : k = i
    · subst j
      subst k
      simp only [crossGrad,outer,grad,twiceAxis,d_sn,d_cs,Pi.add_apply,ite_true]
      calc
        _ = 2*((sn i)^2 + (cs i)^2) := by ring
        _ = _ := by rw [circle,mul_one]
    · simp [crossGrad,outer,grad,twiceAxis,d_sn,d_cs,hk]
  · simp [crossGrad,outer,grad,twiceAxis,d_sn,d_cs,hj]

private theorem axis_source (i : I) (f : R) :
    axis_principal m i f = source m f (twiceAxis i) := by
  rw [← axis_sum,source_add]
  rfl

private theorem pair_axis (T : Tensor R) (i : I) : pair T (twiceAxis i) = T i i * 2 := by
  simp [pair,twiceAxis,mul_ite,Finset.sum_ite_irrel]

private theorem both_axis (T : Tensor R) (i j : I) :
    both T (twiceAxis i) j j = 2*(T j i)^2 := by
  simp [both,twiceAxis,mul_ite,Finset.sum_ite_irrel]
  ring

/-- The sum of the four sine/cosine contractions. All lapse and
multiplication factors are still arbitrary smooth functions. -/
theorem axis_contract (i j : I) (N f h : R) :
    Symbol.contract (axis_principal m i f) (Symbol.A m N (axis_principal m j h)) =
      4*N*f*h*m.v*(m.b i j ^ 2 - m.b i i*m.b j j) := by
  rw [axis_source,axis_source,source_contract,pair_axis,pair_axis,pair_axis,both_axis,m.sb j i]
  ring

#print axioms principal_action
#print axioms principal_contract
#print axioms axis_contract
end ADM.Quantum.Forced
