import GowdyVolumeUVPushField

/-! # Number parity and the opposite oscillator shear -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open scoped ComplexConjugate

private def alternate (x : Oscillator) : Oscillator :=
  ⟨fun j => (-1:ℂ)^j * x j, by
    have hp : 0 < (2:ENNReal).toReal := by norm_num
    apply (memℓp_gen_iff hp).mpr
    simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using
      (memℓp_gen_iff hp).mp x.property⟩

private theorem alternate_apply (x : Oscillator) (j : ℕ) :
    alternate x j = (-1:ℂ)^j * x j := rfl

private theorem alternate_sq (x : Oscillator) : alternate (alternate x) = x := by
  ext j
  rw [alternate_apply,alternate_apply,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

def parity : Product.Op Oscillator where
  toFun := alternate
  invFun := alternate
  left_inv := alternate_sq
  right_inv := alternate_sq
  map_add' x y := by
    ext j
    simp only [alternate_apply,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' c x := by
    ext j
    simp only [alternate_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' x := by
    change ‖alternate x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [oscillator_norm_sq,alternate_apply,norm_mul,norm_pow,norm_neg,norm_one,
      one_pow,one_mul]

theorem parity_apply (x : Oscillator) (j : ℕ) : parity x j = (-1:ℂ)^j * x j := rfl

theorem parity_sq (x : Oscillator) : parity (parity x) = x := alternate_sq x

theorem parity_ket (j : ℕ) : parity (ket j) = (-1:ℂ)^j • ket j := by
  ext k
  rw [parity_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
  split <;> simp_all

def parityLabel : Labels ≃ Labels where
  toFun z := ⟨(z.val.1,-z.val.2),by simpa only [norm_neg] using z.property⟩
  invFun z := ⟨(z.val.1,-z.val.2),by simpa only [norm_neg] using z.property⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem parityLabel_val (z : Labels) : (parityLabel z).val = (z.val.1,-z.val.2) := rfl

theorem parity_ray (z : Labels) : parity (ray z) = ray (parityLabel z) := by
  ext j
  rw [parity_apply,ray_apply,ray_apply,parityLabel_val]
  rw [neg_div,neg_eq_neg_one_mul (z.val.2/z.val.1),mul_pow]
  ring

/-- Opposite shear in the two spinor coordinates. -/
def oppKick (g : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 - Complex.I * (g:ℂ)/2 * (z.1-z.2), z.2 - Complex.I * (g:ℂ)/2 * (z.1-z.2))

def oppLabel (g : ℝ) : Labels ≃ Labels :=
  parityLabel.trans ((kickLabel g).trans parityLabel)

theorem oppLabel_val (g : ℝ) (z : Labels) : (oppLabel g z).val = oppKick g z.val := by
  rw [oppLabel,Equiv.trans_apply,Equiv.trans_apply,parityLabel_val,kickLabel_val,parityLabel_val]
  apply Prod.ext <;> simp only [kick,oppKick] <;> ring

def opp (g : ℝ) : Product.Op Oscillator := parity.trans ((push g).trans parity)

theorem opp_apply (g : ℝ) (x : Oscillator) : opp g x = parity (push g (parity x)) := rfl

theorem opp_ray (g : ℝ) (z : Labels) : opp g (ray z) = ray (oppLabel g z) := by
  rw [opp_apply,parity_ray,push_ray,parity_ray]
  rfl

theorem opp_zero (x : Oscillator) : opp 0 x = x := by rw [opp_apply,push_zero,parity_sq]

theorem opp_add (g h : ℝ) (x : Oscillator) : opp g (opp h x) = opp (g+h) x := by
  rw [opp_apply,opp_apply,parity_sq,push_add,opp_apply]

#print axioms parity
#print axioms parity_apply
#print axioms parity_sq
#print axioms parity_ket
#print axioms parityLabel
#print axioms parityLabel_val
#print axioms parity_ray
#print axioms oppKick
#print axioms oppLabel
#print axioms oppLabel_val
#print axioms opp
#print axioms opp_apply
#print axioms opp_ray
#print axioms opp_zero
#print axioms opp_add

end ADM.Gowdy.VolumeUV
