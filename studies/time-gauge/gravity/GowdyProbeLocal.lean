import GowdySpectrum

/-! # A radial number probe on a paired Gowdy oscillator -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open Ladder

/-- Unnormalized Cartesian number kets, built in the position space. -/
def cart (n m : ℕ) := ket₂ (rung n).read (rung m).read

def four : H₂ := (1/8:ℂ) • (cart 4 0 + (2:ℂ) • cart 2 2 + cart 0 4)

theorem vacuum_cart : vacuum₂ = cart 0 0 := by
  rw [cart,rung,Packet.ground_read,vacuum₂]

theorem radial_cart : radial = (1/4:ℂ) • (cart 2 0 + cart 0 2) := by
  simp only [radial,pairedTwo,Packet.two,cart,rung,←Packet.ground_read,
    ket₂_smul_left,ket₂_smul_right]
  module

theorem radial_norm : ⟪radial,radial⟫_ℂ = 1 := by
  rw [radial,inner_smul_left,inner_smul_right,pairedTwo_norm]
  norm_num [map_ofNat]

theorem radial_zero : ⟪vacuum₂,radial⟫_ℂ = 0 := by
  rw [radial,inner_smul_right,pairedTwo_orthogonal,mul_zero]

theorem four_zero : ⟪vacuum₂,four⟫_ℂ = 0 := by
  norm_num [vacuum_cart,four,cart,inner_add_right,inner_smul_right,inner_ket₂,rung_gram]

theorem four_radial : ⟪radial,four⟫_ℂ = 0 := by
  norm_num [radial_cart,four,cart,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,inner_ket₂,rung_gram]

theorem four_norm : ⟪four,four⟫_ℂ = 16 := by
  norm_num [four,cart,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,inner_ket₂,rung_gram,Nat.factorial,map_ofNat]

theorem energy_two (F : Form) :
    Packet.energy F (rung 2) = (5 * (F.mean:ℂ)) • (rung 2).read +
      (F.pair/2) • (rung 4).read + (4 * conj F.pair) • (rung 0).read := by
  have h : Packet.ground.raise.raise.lower.read =
      (Packet.scale 4 Packet.ground.raise).read := by rw [Packet.read_scale,Packet.lift₂]
  rw [Packet.energy_normal]
  simp only [rung,raising Packet.lift₂,Packet.lower_congr h,Packet.lower_scale,Packet.lift₁]
  module

theorem energy_zero (F : Form) :
    Packet.energy F (rung 0) = (F.mean:ℂ) • (rung 0).read + (F.pair/2) • (rung 2).read := by
  simp only [rung,Packet.energy_ground,←Packet.ground_read,Packet.two]
  module

def cartAct (F : Form) (c : ℝ) (n m : ℕ) :=
  ket₂ (Packet.energy F (rung n)) (rung m).read +
    ket₂ (rung n).read (Packet.energy F (rung m)) - (2 * (c:ℂ)) • cart n m

theorem cart_symmetric (F : Form) (c : ℝ) (z : Label) (n m : ℕ) :
    ⟪siteEnergy F c z,cart n m⟫_ℂ = ⟪coherent z,cartAct F c n m⟫_ℂ := by
  simp only [siteEnergy,coherent,cart,cartAct,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,inner_ket₂,
    ←Packet.read_atom,Packet.energy_symmetric,map_mul,map_ofNat,Complex.conj_ofReal]

def side (F : Form) := F.pair • four + (2 * conj F.pair) • vacuum₂

def response (F : Form) (c : ℝ) :=
  (6 * (F.mean:ℂ) - 2 * c) • radial + side F

theorem response_cart (F : Form) (c : ℝ) :
    response F c = (1/4:ℂ) • (cartAct F c 2 0 + cartAct F c 0 2) := by
  simp only [response,side,four,vacuum_cart,radial_cart,cartAct,energy_two,
    energy_zero,cart,ket₂_add_left,ket₂_add_right,ket₂_smul_left,ket₂_smul_right]
  module

theorem response_symmetric (F : Form) (c : ℝ) (z : Label) :
    ⟪siteEnergy F c z,radial⟫_ℂ = ⟪coherent z,response F c⟫_ℂ := by
  rw [radial_cart,response_cart,inner_smul_right,inner_smul_right,inner_add_right,
    inner_add_right,cart_symmetric,cart_symmetric]

theorem side_radial (F : Form) : ⟪radial,side F⟫_ℂ = 0 := by
  have h : ⟪radial,vacuum₂⟫_ℂ = 0 := by rw [←inner_conj_symm,radial_zero,map_zero]
  rw [side,inner_add_right,inner_smul_right,inner_smul_right,four_radial,h]
  ring

theorem orthogonal_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (h : ⟪x,y⟫_ℂ = 0) : ‖x + y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

theorem side_norm (F : Form) : ‖side F‖^2 = 20 * ‖F.pair‖^2 := by
  have h : ⟪four,vacuum₂⟫_ℂ = 0 := by rw [←inner_conj_symm,four_zero,map_zero]
  have h4 : ‖four‖^2 = 16 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),four_norm]
    norm_num
  rw [side,orthogonal_add _ _ (by
    rw [inner_smul_left,inner_smul_right,h,mul_zero,mul_zero]),
    norm_smul,norm_smul,mul_pow,h4,vacuum₂_norm,norm_mul,Complex.norm_conj]
  norm_num
  ring

#print axioms response_symmetric
#print axioms side_radial
#print axioms side_norm
end ADM.Gowdy.Operator.Probe
