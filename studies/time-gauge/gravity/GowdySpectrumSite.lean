import GowdySpectrumCanonical

/-!
# Exact modewise diagonalization

The normal form is `ν(Q²+P²)`. Its subtraction is unchanged.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Triangular
variable {r : ℝ} (hr : 0 < r) (s : ℝ)


theorem transform_energy (F : Form) (f g : Packet) :
    ⟪Packet.energy F f,V hr s g.read⟫_ℂ =
    (((F.xx + 2*F.sym*s + F.pp*s^2)*r^2:ℝ):ℂ) * ⟪f.read,V hr s g.Q.Q.read⟫_ℂ +
    ((F.sym + F.pp*s:ℝ):ℂ) *
      (⟪f.read,V hr s g.P.Q.read⟫_ℂ + ⟪f.read,V hr s g.Q.P.read⟫_ℂ) +
    ((F.pp / r^2:ℝ):ℂ) * ⟪f.read,V hr s g.P.P.read⟫_ℂ := by
  simp only [Packet.energy_action,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    P_weak,Q_weak]
  push_cast
  have h0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

end Triangular

def diagonal (F : Form) : Form := ⟨frequency F,0,frequency F⟩

@[simp] theorem diagonal_mean (F : Form) : (diagonal F).mean = frequency F := by
  rw [Form.mean,diagonal]
  dsimp only
  ring

@[simp] theorem diagonal_pair (F : Form) : (diagonal F).pair = 0 := by
  apply Complex.ext <;> simp [diagonal,Form.pair]

namespace Stable

variable {F : Form} (h : Stable F)

def U₁ : Unitary := U (normalizer F) h.diag_det
def U₂ := Weyl.pair h.U₁ h.U₁

theorem energy (f g : Packet) :
    ⟪Packet.energy F f,h.U₁ g.read⟫_ℂ = ⟪f.read,h.U₁ (Packet.energy (diagonal F) g)⟫_ℂ := by
  change ⟪_,Triangular.V h.radius_pos (chirp F) g.read⟫_ℂ =
    ⟪_,Triangular.V h.radius_pos (chirp F) _⟫_ℂ
  rw [Triangular.transform_energy,h.xx_eq,h.pp_eq,h.chirp_eq,add_neg_cancel]
  simp only [Packet.energy_action,diagonal,map_add,map_smul,inner_add_right,
    inner_smul_right,Complex.ofReal_zero,zero_mul,add_zero]

theorem energy_atom (q p r s : ℝ) :
    ⟪Packet.energy F (.atom q p),h.U₁ (W r s Weyl.vacuum)⟫_ℂ =
    ⟪W q p Weyl.vacuum,h.U₁ (Packet.energy (diagonal F) (.atom r s))⟫_ℂ := by
  rw [←Packet.read_atom,←Packet.read_atom,h.energy]

theorem energy_pair (c : ℝ) (z w : Label) :
    ⟪siteEnergy F c z,h.U₂ (coherent w)⟫_ℂ =
      ⟪coherent z,h.U₂ (siteEnergy (diagonal F) c w)⟫_ℂ := by
  simp only [siteEnergy,U₂,coherent,map_sub,map_add,map_smul,pair_ket₂,
    inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,inner_ket₂,h.energy_atom,map_mul,map_ofNat,Complex.conj_ofReal]

end Stable

namespace Strict
variable {A : Prescription} (h : Strict A)

def normal : Prescription where
  F i := diagonal (A.F i)
  c := A.c
  pair := by simp; exact summable_zero
  scalar := by
    simp only [diagonal_mean]
    exact (A.scalar.of_abs.sub h.toForward.loss_summable).abs.congr fun i => by
      congr 1
      ring

theorem normal_site (i : ℕ) (w z : Label) :
    ⟪siteEnergy (A.F i) (A.c i) w,h.two i (coherent z)⟫_ℂ =
      ⟪coherent w,h.two i (siteEnergy (h.normal.F i) (h.normal.c i) z)⟫_ℂ :=
  (h.stable i).energy_pair _ _ _

end Strict
#print axioms Triangular.transform_energy
#print axioms Stable.energy_pair
#print axioms Strict.normal_site
end ADM.Gowdy.Operator.Spectrum
