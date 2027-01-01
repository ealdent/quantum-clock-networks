import NormalMatter

/-! # Metric fluxes are genuine first-order derivations on the local polynomial representation -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

theorem wave_move (a b : L) : move (mult a) (mult b) = 0 := by
  change Complex.I • br (mult a) (mult b) = 0
  rw [br_mult,smul_zero]

theorem kernel_delta (N : R) (a : L) (s : region.calculus.Shift)
    (hs : ∀ z, s.X z = (kernel N).A z (region.mom z a))
    (z : Q) (p : Poly L) :
    Poly.ev (region.calculus.value z)
      (Poly.gamma (normal (Interaction.const 0) 0 N).N (.atom a) p) =
    Poly.ev (region.calculus.value z) (Poly.delta s.S p) := by
  have sym := (normal (Interaction.const 0) 0 N).sym z
  rw [sym.gamma_value,sym.symm,region.calculus.delta_value z _ _ (s.value z),hs]
  rfl

theorem flux_at (N : R) (a : L) (s : region.calculus.Shift)
    (hs : ∀ z, s.X z = (kernel N).A z (region.mom z a)) (u : Interaction) (r : ℝ) :
    move (H u r N) (mult a) = (2:ℂ) • Calculus.D s := by
  rw [H_base,add_move,wave_move,add_zero]
  change Complex.I • br (gravK N) (mult a) = _
  apply LinearMap.ext
  intro p
  obtain ⟨b,c,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    gravK_mul_wave,LinearMap.smul_apply,Calculus.D_wave]
  change Complex.I * (-2 * Domain.amp _ _ _ z) =
    2 * (-Complex.I * Domain.amp _ _ _ z)
  simp only [Domain.amp,kernel_delta N a s hs]
  ring

theorem flux_derivative (a : L) (s : region.calculus.Shift) (hs : ∀ z, s.X z = step a z)
    (u : Interaction) (r : ℝ) :
    move (H u r 1) (mult a) = (2:ℂ) • Calculus.D s :=
  flux_at 1 a s hs u r

theorem shift_read (s : region.calculus.Shift) (a : L) :
    move (Calculus.D s) (mult a) = mult (s.S a) := by
  apply LinearMap.ext
  intro p
  obtain ⟨b,c,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [move_apply,mult_wave,Calculus.D_wave,Calculus.D_wave]
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_sub,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,map_smul,mult_apply,Domain.wave,Domain.amp,Poly.delta,Poly.ev,
    Complex.ofReal_mul,Complex.ofReal_add]
  ring_nf
  simp only [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

theorem shift_scale (s t : region.calculus.Shift) (c : ℝ) (hs : ∀ z, s.X z = c • t.X z) :
    Calculus.D s = (c:ℂ) • Calculus.D t := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  have e (q : Poly L) : Poly.ev (region.calculus.value z) (Poly.delta s.S q) =
      c * Poly.ev (region.calculus.value z) (Poly.delta t.S q) := by
    rw [region.calculus.delta_value z _ _ (s.value z),
      region.calculus.delta_value z _ _ (t.value z),hs,map_smul,smul_eq_mul]
  rw [LinearMap.smul_apply,Calculus.D_wave,Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z = c * (-Complex.I * Domain.amp _ _ _ z)
  simp only [Domain.amp,e,Complex.ofReal_mul]
  ring

#print axioms wave_move
#print axioms kernel_delta
#print axioms flux_at
#print axioms flux_derivative
#print axioms shift_read
#print axioms shift_scale
end ADM.Quantum.NormalField
