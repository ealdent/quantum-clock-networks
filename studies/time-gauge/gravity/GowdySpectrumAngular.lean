import GowdySpectrumCircular

/-!
# Joint energy and rotation eigenvectors at one frequency

A pair of occupations `(n,m)` contributes `2 ν (n+m)` above the
subtracted ground level. Its residual rotation phase is `(m-n) θ`.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Circular

theorem coherent_ext {x y : H₂}
    (e : ∀ z, ⟪x,coherent z⟫_ℂ = ⟪y,coherent z⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  intro v
  exact coherent_total.induction (fun t => ⟪x,t⟫_ℂ = ⟪y,t⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun a b ha hb => by simp only [inner_add_right,ha,hb])
    (fun c a ha => by simp only [inner_smul_right,ha]) e v

theorem coefficient (j : ℕ × ℕ) (z : Label) :
    ⟪state j,coherent z⟫_ℂ =
      ((Ladder.factor j.1:ℂ) * Ladder.factor j.2) *
       (fstZ (polar z)^j.1 * sndZ (polar z)^j.2) * ⟪vacuum₂,coherent z⟫_ℂ := by
  rw [← transform.inner_map_map (state j),state,LinearIsometryEquiv.apply_symm_apply,
    ← transform.inner_map_map vacuum₂, transform_vacuum,transform_coherent]
  simp only [Ladder.axis,vacuum₂,coherent,inner_ket₂,Ladder.basis_overlap,fstZ,sndZ]
  ring

def charge (j : ℕ × ℕ) : ℝ := (j.2:ℝ) - j.1

theorem rotation_coefficient (j : ℕ × ℕ) (θ : ℝ) (z : Label) :
    ⟪state j,coherent (Label.rot θ z)⟫_ℂ = phase (charge j * θ) * ⟪state j,coherent z⟫_ℂ := by
  have e : ⟪vacuum₂,coherent (Label.rot θ z)⟫_ℂ = ⟪vacuum₂,coherent z⟫_ℂ := by
    rw [← R_coherent,← (R θ).inner_map_map vacuum₂ (coherent z),R_vacuum]
  have ep : phase (-θ)^j.1 * phase θ^j.2 = phase (charge j * θ) := by
    rw [phase,phase,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,charge]
    push_cast
    ring_nf
  rw [coefficient,coefficient,e,first_rot,second_rot,mul_pow,mul_pow,←ep]
  ring

theorem rotate (j : ℕ × ℕ) (θ : ℝ) :
    R θ (state j) = phase (charge j * θ) • state j := by
  apply coherent_ext
  intro z
  obtain ⟨w,rfl⟩ := Label.rot_surjective θ z
  rw [← R_coherent,(R θ).inner_map_map,inner_smul_left,R_coherent,rotation_coefficient,
    ← mul_assoc,Complex.conj_mul',phase_norm,Complex.ofReal_one,one_pow,one_mul]

theorem transform_energy (F : Form) (c : ℝ) (z : Label) :
    transform (siteEnergy (diagonal F) c z) = siteEnergy (diagonal F) c (polar z) := by
  apply coherent_ext
  intro v
  obtain ⟨w,rfl⟩ := polar_surj v
  rw [← transform_coherent,LinearIsometryEquiv.inner_map_map,transform_coherent,
    ←siteEnergy_symmetric,←siteEnergy_symmetric,siteEnergy_symbol,siteEnergy_symbol,
    polar_overlap,diagonal_pair]
  simp only [map_zero,zero_div,zero_mul,add_zero,←transform_coherent,
    LinearIsometryEquiv.inner_map_map]

def count (j : ℕ × ℕ) : ℕ := j.1 + j.2

def energy (F : Form) (c : ℝ) (j : ℕ × ℕ) :=
  2*(frequency F-c) + 2*frequency F*count j

theorem axis_energy (F : Form) (c : ℝ) (j : ℕ × ℕ) (z : Label) :
    ⟪siteEnergy (diagonal F) c z,Ladder.axis j⟫_ℂ =
    (energy F c j:ℂ) * ⟪coherent z,Ladder.axis j⟫_ℂ := by
  simp only [siteEnergy,Ladder.axis,coherent,inner_sub_left,inner_add_left,
    inner_smul_left,inner_ket₂,←Packet.read_atom,Ladder.basis,←Packet.energy_symmetric,
    Ladder.eigen,inner_smul_right,map_mul,map_ofNat,Complex.conj_ofReal,energy,count]
  push_cast
  ring

theorem state_energy (F : Form) (c : ℝ) (j : ℕ × ℕ) (z : Label) :
    ⟪siteEnergy (diagonal F) c z,state j⟫_ℂ =
    (energy F c j:ℂ) * ⟪coherent z,state j⟫_ℂ := by
  rw [← transform.inner_map_map (siteEnergy _ _ _),← transform.inner_map_map (coherent z),
    state,LinearIsometryEquiv.apply_symm_apply,transform_energy,transform_coherent,axis_energy]

#print axioms rotate
#print axioms state_energy
end Circular
end ADM.Gowdy.Operator.Spectrum
