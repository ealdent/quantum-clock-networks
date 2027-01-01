import GowdyBeamWeight
import GowdyPhysicalRestricted

/-! # Local Weyl tests and the error on a coherent product -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def size (v : Label) := v.q^2 + v.p^2 + (v.r^2 + v.s^2)
def scale (a : ℝ) (v : Label) : Label := ⟨a*v.q,a*v.p,a*v.r,a*v.s⟩

theorem size_nonneg (v : Label) : 0 ≤ size v := by unfold size; positivity

theorem size_scale (a : ℝ) (v : Label) : size (scale a v) = a^2*size v := by
  simp only [scale,size]
  ring

theorem weyl_value (v z : Label) :
    ⟪coherent z,W₂ v (coherent z)⟫_ℂ = phase (Label.symp v z) * (Real.exp (-size v/4):ℂ) := by
  rw [W₂_coherent,inner_smul_right,coherent_gram,←mul_assoc,←phase_add]
  congr 2
  · unfold Label.symp Label.plus
    dsimp
    ring
  have he : Label.distanceSq z (Label.plus v z) = size v := by
    simp [Label.distanceSq,Label.plus,size]
  rw [he]

theorem weyl_error_sq (v z : Label) :
    ‖phase (Label.symp v z) • coherent z - W₂ v (coherent z)‖^2 ≤ size v / 2 := by
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,phase_norm,LinearIsometryEquiv.norm_map,coherent_norm,
    inner_smul_left,weyl_value,←mul_assoc,Complex.conj_mul',phase_norm]
  simp [Complex.exp_re]
  linarith [Real.add_one_le_exp (-size v / 4)]

theorem gen_norm (w : Modes) : ‖gen w‖ = 1 := by
  have h := gen_inner w
  rw [inner_self_eq_norm_sq_to_K] at h
  have H : ‖gen w‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow,Complex.ofReal_one] using h
  nlinarith [norm_nonneg (gen w)]

theorem slot_norm (w : Modes) (i : ℕ) (x : H₂) :
    ‖slot (pack w) i x‖ = ‖x‖ := by
  have h := norm_fill (pack w) i ((pack w).val i)
  rw [fill_self,show ‖(pack w).val i‖ = 1 from coherent_norm _,mul_one] at h
  rw [slot_apply,norm_fill,←h,show ‖ket (pack w)‖ = 1 from gen_norm w,one_mul]

theorem site_error (w : Modes) (i : ℕ) (v : Label) :
    ‖Local i v (gen w) - phase (Label.symp v (w.val i)) • gen w‖ ≤
      Real.sqrt (size v) := by
  rw [gen,←slot_self (pack w) i,Local,site_slot,←map_smul,←map_sub,slot_norm,norm_sub_rev]
  exact Real.le_sqrt_of_sq_le ((weyl_error_sq v (w.val i)).trans (by linarith [size_nonneg v]))

theorem transfer_adj (M : Step) (hd : M.det = 1) (v : Label) :
    Label.transfer M (Label.transfer M.adj v) = v := by
  cases v with
  | mk q p r s =>
    simp only [Label.transfer,Step.adj,Step.top,Step.bot]
    unfold Step.det at hd
    congr 1
    · linear_combination q * hd
    · linear_combination p * hd
    · linear_combination r * hd
    linear_combination s * hd

theorem symp_adj (M : Step) (v z : Label) :
    Label.symp (Label.transfer M.adj v) z = Label.symp v (Label.transfer M z) := by
  simp only [Label.symp,Label.transfer,Step.adj,Step.top,Step.bot]
  ring

def fromOne (t : Time) := evolution Fock.origin t
def matrix (t : Time) (i : ℕ) := Fock.transfer Fock.origin t i

theorem evolving_error (t : Time) (w : Modes) (i : ℕ) (v : Label) :
    ‖Local i v (fromOne t (gen w)) -
      phase (Label.symp v (Label.transfer (matrix t i) (w.val i))) • fromOne t (gen w)‖ ≤
      Real.sqrt (size (Label.transfer (matrix t i).adj v)) := by
  have h := site_error w i (Label.transfer (matrix t i).adj v)
  rw [← (fromOne t).norm_map,map_sub,map_smul,symp_adj] at h
  unfold fromOne matrix at *
  rw [covariant Fock.origin t,transfer_adj _ (Fock.determinant Fock.origin t i)] at h
  exact h

#print axioms weyl_error_sq
#print axioms evolving_error

end ADM.Gowdy.Beam
