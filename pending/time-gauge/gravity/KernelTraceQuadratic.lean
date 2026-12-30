import KernelTraceEnergy

/-! # The energy is a complex Hilbert seminorm squared at each configuration -/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

private theorem row_scale (z : Q) (c : ℝ) (p : Poly L) (x : Point) (i j : J) :
    region.mixedRow z (.mul (.lit c) p) x i j = c • region.mixedRow z p x i j := by
  simp only [Region.mixedRow,Calculus.val,Poly.ev_lit,Calculus.grad,Pi.zero_apply,
    map_zero,smul_zero,zero_smul,zero_add,add_zero,Pi.smul_apply,Pi.add_apply]

private theorem row_rotate (z : Q) (c : ℂ) (p q : Poly L) (i j : J) :
    rowMass (Domain.scale1 c p q) i j z + rowMass (Domain.scale2 c p q) i j z =
      ‖c‖^2 • (rowMass p i j z + rowMass q i j z) := by
  apply eval_ext
  intro x
  simp only [map_add,map_smul,smul_eq_mul,rowMass_eval,Domain.scale1,Domain.scale2]
  have e (a b : Poly L) : region.mixedRow z (.add a b) x i j =
      region.mixedRow z a x i j + region.mixedRow z b x i j := rfl
  rw [e,e,row_scale,row_scale,row_scale,row_scale,mass_rotate,Complex.sq_norm,
    Complex.normSq_apply,sq,sq]

private theorem size_rotate (z : Q) (c : ℂ) (p q : Poly L) :
    size z (Domain.scale1 c p q) + size z (Domain.scale2 c p q) =
      ‖c‖^2 * (size z p + size z q) := by
  simp only [size, ← Finset.sum_add_distrib, ← map_add, row_rotate, map_smul, smul_eq_mul,
    Finset.mul_sum]

private theorem realEnergy_rotate (z : Q) (c : ℂ) (p q : Poly L) :
    realEnergy z (Domain.scale1 c p q) + realEnergy z (Domain.scale2 c p q) =
      ‖c‖^2 * (realEnergy z p + realEnergy z q) := by
  unfold realEnergy
  rw [add_add_add_comm,size_rotate]
  simp only [Domain.scale1,Domain.scale2,Calculus.val,Poly.ev_add,Poly.ev_mul,Poly.ev_lit,
    Complex.sq_norm,Complex.normSq_apply]
  ring

theorem energy_smul (z : Q) (c : ℂ) (p : Wave) :
    energy z (c • p) = ‖c‖^2 * energy z p := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  rw [show c • Domain.wave region.calculus.value a b =
      Domain.wave _ (Domain.scale1 c a b) (Domain.scale2 c a b) from
    Subtype.ext (Domain.amp_scale _ _ _ _).symm,energy_eval,energy_eval,realEnergy_rotate]

private def minus (p q : Poly L) : Poly L := .add p (.mul (.lit (-1)) q)

private theorem real_add_sub (z : Q) (p q : Poly L) :
    realEnergy z (.add p q) + realEnergy z (minus p q) = 2*realEnergy z p + 2*realEnergy z q := by
  let c : ℂ := 1 + Complex.I
  have e1 : realEnergy z (Domain.scale1 c p q) = realEnergy z (minus p q) := by
    apply realEnergy_congr
    intro y
    simp [Domain.scale1,minus,Calculus.val,c]
  have e2 : realEnergy z (Domain.scale2 c p q) = realEnergy z (.add p q) := by
    apply realEnergy_congr
    intro y
    simp [Domain.scale2,Calculus.val,c]
  have e3 : ‖c‖^2 = 2 := by simp [c,Complex.sq_norm,Complex.normSq_apply]; norm_num
  rw [add_comm,← e1,← e2,realEnergy_rotate,e3,mul_add]

private theorem wave_sub (a b c d : Poly L) :
    Domain.wave region.calculus.value a b - Domain.wave region.calculus.value c d =
      Domain.wave region.calculus.value (minus a c) (minus b d) := by
  apply Subtype.ext
  funext z
  change Domain.amp _ a b z - Domain.amp _ c d z = Domain.amp _ _ _ z
  simp only [minus,Domain.amp,Poly.ev_add,Poly.ev_mul,Poly.ev_lit,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem energy_add_sub (z : Q) (p q : Wave) :
    energy z (p+q) + energy z (p-q) = 2 * energy z p + 2 * energy z q := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  obtain ⟨c,d,rfl⟩ := Domain.cases _ q
  rw [show Domain.wave region.calculus.value a b + Domain.wave region.calculus.value c d =
      Domain.wave _ (.add a c) (.add b d) from Subtype.ext (Domain.amp_add _ _ _ _ _).symm,
    wave_sub,energy_eval,energy_eval,energy_eval,energy_eval,add_add_add_comm,real_add_sub,real_add_sub]
  ring

#print axioms energy_smul
#print axioms energy_add_sub
end ADM.Quantum.KernelTrace
