import GowdyOperatorDomain

/-!
# Symmetric canonical operators and Gaussian ladder states
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1200000
namespace Packet

theorem inner_read (f g : Packet) :
    ⟪f.read,g.read⟫_ℂ = ∫ x, conj (f.ψ x) * g.ψ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.read_ae,g.read_ae] with x hf hg
  rw [hf,hg]
  exact RCLike.inner_apply' _ _

theorem Q_symmetric (f g : Packet) :
    ⟪f.read,g.Q.read⟫_ℂ = ⟪f.Q.read,g.read⟫_ℂ := by
  rw [inner_read,inner_read]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ψ,map_mul,Complex.conj_ofReal]
  ring

theorem D_skew (f g : Packet) :
    ⟪f.read,g.D.read⟫_ℂ = -⟪f.D.read,g.read⟫_ℂ := by
  rw [inner_read,inner_read]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => conj (f.ψ x)) (u' := fun x => conj (f.D.ψ x)) (v := g.ψ) (v' := g.D.ψ)
    (fun x => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (f.smooth x))
    g.smooth (f.mem.star.integrable_mul g.D.mem) (f.D.mem.star.integrable_mul g.mem)
    (f.mem.star.integrable_mul g.mem)

theorem P_symmetric (f g : Packet) :
    ⟪f.read,g.P.read⟫_ℂ = ⟪f.P.read,g.read⟫_ℂ := by
  simp only [P,read_scale,inner_smul_right,inner_smul_left,D_skew,map_neg,Complex.conj_I]
  ring

theorem Q_add (f g : Packet) : (add f g).Q.read = f.Q.read + g.Q.read := by
  rw [← read_add]
  exact read_eq.mpr (funext fun x => mul_add _ _ _)

theorem Q_scale (c : ℂ) (f : Packet) : (scale c f).Q.read = c • f.Q.read := by
  rw [← read_scale]
  exact read_eq.mpr (funext fun x => mul_left_comm _ _ _)

theorem ccr (f : Packet) : f.P.Q.read - f.Q.P.read = Complex.I • f.read := by
  simp only [P,D,Q_scale,read_scale,read_add]
  module

def lower (f : Packet) := add f.Q f.D

def raise (f : Packet) := add f.Q (scale (-1) f.D)

theorem adjoint (f g : Packet) :
    ⟪f.read,g.raise.read⟫_ℂ = ⟪f.lower.read,g.read⟫_ℂ := by
  simp only [raise,lower,read_add,read_scale,inner_add_right,inner_add_left,
    inner_smul_right,Q_symmetric,D_skew]
  ring

theorem adjoint' (f g : Packet) :
    ⟪f.read,g.lower.read⟫_ℂ = ⟪f.raise.read,g.read⟫_ℂ := by
  simp only [raise,lower,read_add,read_scale,inner_add_right,inner_add_left,
    inner_smul_left,Q_symmetric,D_skew,map_neg,map_one]
  ring

theorem lower_congr {f g : Packet} (h : f.read = g.read) : f.lower.read = g.lower.read := by
  simp only [lower,read_add,Q_congr h,D_congr h]

theorem lower_scale (c : ℂ) (f : Packet) : (scale c f).lower.read = c • f.lower.read := by
  simp only [lower,read_add,Q_scale,D,read_scale,smul_add]

theorem eigen (q p : ℝ) : (atom q p).lower.read = label q p • (atom q p).read := by
  rw [← read_scale]
  apply read_eq.mpr
  funext x
  simp only [lower,D,ψ]
  ring

theorem eigen₂ (q p : ℝ) : (atom q p).lower.lower.read =
    label q p ^ 2 • (atom q p).read := by
  have h := eigen q p
  rw [← read_scale] at h
  rw [lower_congr h,lower_scale,eigen,smul_smul,pow_two]

def ground := atom 0 0

theorem ground_read : ground.read = vacuum := by rw [ground,read_atom,W_zero]

theorem ground_lower : ground.lower.read = 0 := by simp [ground,eigen,label]

theorem lift₁ : ground.raise.lower.read = (2:ℂ) • ground.read := by
  rw [← read_scale]
  apply read_eq.mpr
  funext x
  simp only [ground,lower,raise,D,ψ,label,Complex.ofReal_zero]
  ring

theorem lift₂ : ground.raise.raise.lower.read = (4:ℂ) • ground.raise.read := by
  rw [← read_scale]
  apply read_eq.mpr
  funext x
  simp only [ground,lower,raise,D,ψ,label,Complex.ofReal_zero]
  ring

def two : H := (1/2:ℂ) • ground.raise.raise.read

theorem ground_norm : ⟪ground.read,ground.read⟫_ℂ = 1 := by
  rw [ground_read,inner_self_eq_norm_sq_to_K,vacuum_norm]
  norm_num

theorem two_orthogonal : ⟪vacuum,two⟫_ℂ = 0 := by
  rw [←ground_read,two,inner_smul_right,adjoint,ground_lower,inner_zero_left,mul_zero]

theorem two_norm : ⟪two,two⟫_ℂ = 2 := by
  rw [two,inner_smul_right,inner_smul_left,adjoint,lift₂,inner_smul_left,
    adjoint,lift₁,inner_smul_left,ground_norm]
  norm_num [map_ofNat]

theorem two_ae : ⇑two =ᵐ[volume] fun x : ℝ => (2 * (x:ℂ)^2 - 1) * vacuum x := by
  rw [← ground_read,two]
  filter_upwards [Lp.coeFn_smul (1/2:ℂ) ground.raise.raise.read,
    ground.raise.raise.read_ae,ground.read_ae] with x hx h h'
  rw [hx,Pi.smul_apply,h,h',smul_eq_mul]
  simp only [ground,raise,D,ψ,label,Complex.ofReal_zero]
  ring

end Packet
#print axioms Packet.inner_read
#print axioms Packet.Q_symmetric
#print axioms Packet.D_skew
#print axioms Packet.P_symmetric
#print axioms Packet.ccr
#print axioms Packet.adjoint
#print axioms Packet.eigen
#print axioms Packet.eigen₂
#print axioms Packet.ground_lower
#print axioms Packet.two_orthogonal
#print axioms Packet.two_norm
#print axioms Packet.two_ae
end ADM.Gowdy.Operator
