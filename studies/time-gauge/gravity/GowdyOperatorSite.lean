import GowdyOperatorEnergy
import GowdyPair

/-!
# Paired quadratic operators on the cosine and sine factors
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1200000

def origin : Label := ⟨0,0,0,0⟩

theorem rot_origin (θ : ℝ) : Label.rot θ origin = origin := by simp [Label.rot,origin]

theorem coherent_origin : coherent origin = vacuum₂ := by simp [coherent,origin,W_zero,vacuum₂]

theorem coherent_norm (z : Label) : ‖coherent z‖ = 1 := by
  rw [←W₂_vacuum,LinearIsometryEquiv.norm_map,vacuum₂_norm]

def pairedTwo : H₂ := ket₂ Packet.two vacuum + ket₂ vacuum Packet.two

theorem pairedTwo_orthogonal : ⟪vacuum₂,pairedTwo⟫_ℂ = 0 := by
  simp only [vacuum₂,pairedTwo,inner_add_right,inner_ket₂,Packet.two_orthogonal]
  ring

theorem pairedTwo_norm : ⟪pairedTwo,pairedTwo⟫_ℂ = 4 := by
  have hv : ⟪vacuum,vacuum⟫_ℂ = 1 := Packet.ground_read ▸ Packet.ground_norm
  simp only [pairedTwo,inner_add_left,inner_add_right,inner_ket₂,Packet.two_orthogonal,
    Packet.two_norm,hv]
  ring

/-- Both real harmonics contribute the same scalar subtraction c. -/
def siteEnergy (F : Form) (c : ℝ) (z : Label) : H₂ :=
  ket₂ (Packet.energy F (.atom z.q z.p)) (W z.r z.s vacuum) +
    ket₂ (W z.q z.p vacuum) (Packet.energy F (.atom z.r z.s)) -
    (2 * (c:ℂ)) • coherent z

theorem siteEnergy_origin (F : Form) (c : ℝ) :
    siteEnergy F c origin = (2 * ((F.mean:ℂ) - c)) • vacuum₂ + F.pair • pairedTwo := by
  rw [siteEnergy,coherent_origin]
  change ket₂ (Packet.energy F Packet.ground) (W 0 0 vacuum) +
    ket₂ (W 0 0 vacuum) (Packet.energy F Packet.ground) - _ = _
  simp only [W_zero,Packet.energy_ground,ket₂_add_left,ket₂_add_right,ket₂_smul_left,
    ket₂_smul_right,pairedTwo,vacuum₂]
  module

theorem siteEnergy_symmetric (F : Form) (c : ℝ) (w z : Label) :
    ⟪coherent w,siteEnergy F c z⟫_ℂ = ⟪siteEnergy F c w,coherent z⟫_ℂ := by
  simp only [siteEnergy,coherent,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,inner_smul_left,inner_smul_right,inner_ket₂,←Packet.read_atom,
    Packet.energy_symmetric,map_mul,map_ofNat,Complex.conj_ofReal]

def fstZ (z : Label) := label z.q z.p

def sndZ (z : Label) := label z.r z.s

def quad (z : Label) := (fstZ z)^2 + (sndZ z)^2

def overlap (w z : Label) := conj (fstZ w) * fstZ z + conj (sndZ w) * sndZ z

theorem siteEnergy_symbol (F : Form) (c : ℝ) (w z : Label) :
    ⟪coherent w,siteEnergy F c z⟫_ℂ =
      ((F.mean:ℂ) * (overlap w z + 2) + F.pair/2 * conj (quad w) +
        conj F.pair/2 * quad z - 2*c) * ⟪coherent w,coherent z⟫_ℂ := by
  simp only [siteEnergy,coherent,inner_sub_right,inner_add_right,inner_smul_right,
    inner_ket₂,Packet.energy_atom,Packet.symbol,overlap,quad,fstZ,sndZ,map_add,map_pow]
  ring

theorem fstZ_rot (θ : ℝ) (z : Label) :
    fstZ (Label.rot θ z) = Real.cos θ * fstZ z + Real.sin θ * sndZ z := by
  simp only [fstZ,sndZ,label,Label.rot]
  push_cast
  ring

theorem sndZ_rot (θ : ℝ) (z : Label) :
    sndZ (Label.rot θ z) = -(Real.sin θ:ℂ) * fstZ z + Real.cos θ * sndZ z := by
  simp only [fstZ,sndZ,label,Label.rot]
  push_cast
  ring

theorem rot_circle (θ : ℝ) : (Real.sin θ:ℂ)^2 + (Real.cos θ:ℂ)^2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq θ

theorem quad_rot (θ : ℝ) (z : Label) : quad (Label.rot θ z) = quad z := by
  simp only [quad,fstZ_rot,sndZ_rot]
  linear_combination ((fstZ z)^2 + (sndZ z)^2) * rot_circle θ

theorem overlap_rot (θ : ℝ) (w z : Label) :
    overlap (Label.rot θ w) (Label.rot θ z) = overlap w z := by
  simp only [overlap,fstZ_rot,sndZ_rot,map_add,map_mul,map_neg,Complex.conj_ofReal]
  linear_combination (conj (fstZ w) * fstZ z + conj (sndZ w) * sndZ z) * rot_circle θ

theorem siteEnergy_rot (F : Form) (c θ : ℝ) (z : Label) :
    R θ (siteEnergy F c z) = siteEnergy F c (Label.rot θ z) := by
  apply ext_inner_left ℂ
  refine coherent_total.induction _ (isClosed_eq (by fun_prop) (by fun_prop))
    (by simp) (fun x y hx hy => by simp only [inner_add_left,hx,hy])
    (fun d x hx => by simp only [inner_smul_left,hx]) ?_
  intro w
  obtain ⟨v,rfl⟩ := Label.rot_surjective θ w
  rw [←R_coherent,(R θ).inner_map_map,R_coherent,siteEnergy_symbol,siteEnergy_symbol,
    overlap_rot,quad_rot,quad_rot,←R_coherent,←R_coherent,(R θ).inner_map_map]

theorem pairedTwo_rot (θ : ℝ) : R θ pairedTwo = pairedTwo := by
  have h := siteEnergy_rot ⟨1,0,-1⟩ 0 θ origin
  rw [rot_origin,siteEnergy_origin] at h
  have hp : (Form.mk 1 0 (-1)).pair = 1 := by
    apply Complex.ext <;> norm_num [Form.pair]
  simpa [hp,Form.mean] using h

#print axioms coherent_origin
#print axioms coherent_norm
#print axioms pairedTwo_orthogonal
#print axioms pairedTwo_norm
#print axioms siteEnergy_origin
#print axioms siteEnergy_symmetric
#print axioms siteEnergy_symbol
#print axioms siteEnergy_rot
#print axioms pairedTwo_rot
end ADM.Gowdy.Operator
