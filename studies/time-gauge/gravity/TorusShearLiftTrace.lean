import TorusShearLiftCofactor

/-! # A second trace of the metric contractions recovers the bare inverse -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open Forced (selector selector_sym pair_selector both_selector)
open NormalField.Erase (push push_label)

private def quarter (R : Type) [CommRing R] [Algebra ℝ R] := constR R (1/4)

private def drift (z : Q) (A : Tensor R) : Tensor R :=
  (quarter R * pair A (g z).b) • (g z).q - A

private theorem drift_sym (z : Q) (hA : ADM.Sym A) : ADM.Sym (drift z A) := by
  intro i j
  simp only [drift,Pi.sub_apply,Pi.smul_apply,(g z).sq i j,hA i j]

theorem density_step (z : Q) (hA : ADM.Sym A) :
    step (density A) z =
      pack (((constR R (1/4) * pair A (g z).b) • (g z).q - A),0) := by
  funext j
  rw [← read_X,X_density hA]
  have sub (a b : L) : region.read z (a-b) = region.read z a - region.read z b :=
    map_sub (region.read z) _ _
  rw [sub,map_mul,map_mul,inverse_read,show region.read z (constR L (1/4)) =
    constR R (1/4) from (region.read z).commutes _]
  rcases j with _ | ⟨i,k⟩
  · simp [base,pack,prescribed]
  · simp only [base,pack,prescribed,read_q,Region.read_const,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul]

private def first (A B : Tensor R) : L :=
  quarter L * inverse A * position B + region.constant (-pair B A)

private theorem first_read (hA : ADM.Sym A) (B : Tensor R) :
    push (density A) (ofLabel (position B)) = ofLabel (first A B) := by
  rw [push_label]
  apply (ofLabel_eq _ _).mpr
  intro z
  rw [gamma_step,position_vel,density_step z hA,project_pack _ (drift_sym z hA),unpack_pack]
  change avg (pair B (drift z A)) = avg (region.read z (first A B))
  rw [drift,pair_sub,pair_mul,first,map_add,map_mul,map_mul,inverse_read,position_read,
    Region.read_const,show region.read z (quarter L) = quarter R from
    (region.read z).commutes _,sub_eq_add_neg]

private theorem trace_cell (z : Q) (hA : ADM.Sym A) (i j : I) :
    (push (density (selector i j)) (push (density A) (ofLabel (coord i j)))).val z =
      avg (quarter R * ((both (g z).b A i j) * (g z).q i j -
        pair A (g z).b * selector i j i j)) := by
  have hs := selector_sym (A:=R) i j
  have choose := pair_selector i j (drift_sym z hs)
  unfold drift quarter at choose
  rw [coord,first_read hA,push_label,ofLabel_eval,gamma_step,first,Region.velocity_add,
    Region.velocity_const,add_zero,Region.velocity_mul,Region.velocity_mul,quarter,
    Region.velocity_real,zero_mul,zero_add,position_read,map_mul,inverse_read,
    show region.read z (constR L (1/4)) = constR R (1/4) from (region.read z).commutes _,
    inverse_vel,position_vel,density_step z hs,project_pack _ (drift_sym z hs),unpack_pack,
    pair_selector _ _ (g z).sq,choose]
  unfold quarter
  apply congrArg avg
  have e : both (g z).b (g z).q = (g z).b := by
    rw [both_act,sym_transpose (g z).sb,← act_assoc,(g z).inverse,delta_act]
  rw [both_sub,both_mul,e,pair_sub,pair_mul,pair_both _ _ _ (g z).sb,
    pair_selector _ _ (both_sym _ hA)]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

private theorem selector_trace : (∑ i, ∑ j, selector i j i j : R) = 6 := by
  have e (i j : I) : (selector i j i j : R) =
      half R * (delta i i * delta j j + delta i j * delta j i) := by
    rw [← both_selector,delta_both]
  apply eval_ext
  intro x
  simp [map_ofNat,Fin.sum_univ_three,e,delta,show eval x (half R) = 1/2 from rfl]
  norm_num

/-- The coefficient 5 is the dimension of symmetric tensors minus one.
The trace is over all nine ordered components with the symmetric selector. -/
theorem assemble_inverse (hA : ADM.Sym A) :
    ofLabel (inverse A) = (-4/5:ℝ) • ∑ i, ∑ j,
      push (density (selector i j)) (push (density A) (ofLabel (coord i j))) := by
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,Submodule.coe_sum,
    Finset.sum_apply,trace_cell z hA]
  change avg (region.read z (inverse A)) = _
  rw [inverse_read]
  simp only [← map_sum,← Finset.mul_sum,Finset.sum_sub_distrib,selector_trace]
  rw [← map_smul]
  apply congrArg avg
  change pair A (g z).b = (-4/5:ℝ) •
    (quarter R * (pair (both (g z).b A) (g z).q - pair A (g z).b * 6))
  rw [pair_comm (both _ _),pair_both _ _ _ (g z).sb,both_act,sym_transpose (g z).sb,
    ← act_assoc,(g z).inverse,delta_act]
  apply eval_ext
  intro x
  simp only [map_smul,map_mul,map_sub,map_ofNat,smul_eq_mul,
    show eval x (quarter R) = 1/4 from rfl]
  ring

#print axioms density_step
#print axioms assemble_inverse

end ADM.Quantum.ShearLift
