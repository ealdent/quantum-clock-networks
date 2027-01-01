import HJPhase

/-! # The volume-phase shift on polynomial amplitudes -/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

def rep (a : Integrated) : L := (ofLabel_surjective a).choose
theorem rep_value (a : Integrated) : ofLabel (rep a) = a := (ofLabel_surjective a).choose_spec

theorem mult_eq {a b : L} (h : ofLabel a = ofLabel b) : mult a = mult b := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  rw [mult_apply, mult_apply, (ofLabel_eq _ _).mp h]

def M : Integrated →ₗ[ℝ] Module.End ℂ Wave where
  toFun a := mult (rep a)
  map_add' a b := by
    rw [← mult_add]
    apply mult_eq
    rw [map_add, rep_value, rep_value, rep_value]
  map_smul' c a := by
    change mult (rep (c • a)) = c • mult (rep a)
    rw [← mult_smul]
    apply mult_eq
    rw [map_smul, rep_value, rep_value]

theorem M_label (a : L) : M (ofLabel a) = mult a := mult_eq (rep_value _)

theorem M_apply (a : Integrated) (p : Wave) (z : Q) :
    (M a p).val z = (a.val z : ℂ) * p.val z := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  rw [M_label, ofLabel_eval, mult_apply]

theorem M_comm (a b : Integrated) : M a * M b = M b * M a := mult_comm _ _

theorem D_M (X : Vec R) (a : Integrated) : br (D X) (M a) = -Complex.I • M (shiftAt X a) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  rw [shiftAt_label, M_label, M_label, D_mul]

def tilted (c : ℝ) (N : R) :=
  gravK N + (Complex.I * (c:ℂ)) • br (gravK N) (mult metric.v)

private theorem br_add_smul (A B C : Module.End ℂ Wave) (d : ℂ) :
    br (A + d • B) C = br A C + d • br B C := by
  have h : d • (B*C-C*B) = d • (B*C) - d • (C*B) := by
    apply LinearMap.ext
    intro p
    simp only [LinearMap.smul_apply, LinearMap.sub_apply]
    exact smul_sub d ((B * C) p) ((C * B) p)
  simp only [br, add_mul, mul_add, h, smul_mul_assoc, mul_smul_comm]
  abel

variable (c : ℝ) (N : R)

theorem tilted_first (a : Integrated) :
    br (tilted c N) (M a) seed =
    (-2 * Complex.I * (c:ℂ)) • M (pairAt N volume a) seed := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  rw [volume, pairAt_label, M_label, M_label, tilted, br_add_smul,
    LinearMap.add_apply, gravK_mul, zero_add, gravK_double,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_smul,
    show Complex.I * (c:ℂ) * -2 = -2 * Complex.I * (c:ℂ) by ring]

theorem tilted_second (a b : Integrated) :
    br (br (tilted c N) (M a)) (M b) = (-2:ℂ) • M (pairAt N a b) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  rw [pairAt_label, M_label, M_label, M_label, tilted, br_add_smul, br_add_smul,
    gravK_third, smul_zero, add_zero, gravK_double]

theorem tilted_eq (Λ : ℝ) (h : 3*c^2/8 = 2*Λ) :
    tilted c N + M (curvature N) =
    H (Interaction.const 0) Λ N +
    (Complex.I*(c:ℂ)) • br (H (Interaction.const 0) Λ N) (mult metric.v) +
    ((Complex.I*(c:ℂ))^2/2) •
      br (br (H (Interaction.const 0) Λ N) (mult metric.v)) (mult metric.v) := by
  rw [curvature, M_label]
  exact (H_tilt Λ c N h).symm

#print axioms M_apply
#print axioms D_M
#print axioms tilted_first
#print axioms tilted_second
#print axioms tilted_eq
end ADM.Quantum.HJ
