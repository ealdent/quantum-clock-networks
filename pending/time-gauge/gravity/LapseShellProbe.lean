import LapseShellFace

/-! # Position and weak energy on a reduced list of lapses -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}

/-- No other lapse is required to have a well-defined product
with the volume readings. -/
structure Probe (f : Face d) (u : Study R (State μ F)) (v : Ω → Volume) : Prop where
  mark : ∀ p, ∀ᵐ z ∂μ, (u.F p u.ψ.val) z = ((v z).A p:ℂ) • u.ψ.val z
  back : ∀ N, f.pulses.pulse N → ∀ p,
    ∀ᵐ z ∂μ, (u.base N p) z = ((v z).A p:ℂ) • u.H N u.ψ z

namespace Probe
variable (h : Probe f u v)

include h in
theorem bounded (hp : ∀ z, (v z).Positive) :
    ∃ R₀, f.pulses.Bounded u R₀ := by
  let b N := ‖u.base N 1‖
  obtain ⟨C,hC⟩ := (Set.finite_range (b ∘ f.pulses.M)).bddAbove
  refine ⟨max (b f.primary) C,?_⟩
  intro N hN k p hk
  have hn : b N ≤ max (b f.primary) C := by
    rcases hN with rfl|⟨i,rfl⟩
    · exact le_max_left _ _
    · exact (hC (Set.mem_range_self (f:=b ∘ f.pulses.M) i)).trans (le_max_right _ _)
  refine le_trans ?_ hn
  unfold b
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←rho_norm,←rho_norm]
  refine integral_mono_ae (rho_int _) (rho_int _) ?_
  filter_upwards [rho_weight (h.back N hN p),rho_weight (h.back N hN 1)] with z hz hu
  rw [hz,hu]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    ((v z).cap (hp z) (k:=f.embed k) hk) 2

include h in
theorem read_int (p : R) : Integrable (fun z => (v z).A p * ρ u.ψ.val z) μ := by
  have hi := (L2.integrable_inner (𝕜:=ℂ) u.ψ.val (u.F p u.ψ.val)).re
  refine hi.congr ?_
  filter_upwards [h.mark p] with z hz
  have he : (⟪u.ψ.val z,u.ψ.val z⟫_ℂ).re = ρ u.ψ.val z :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  change (⟪u.ψ.val z,u.F p u.ψ.val z⟫_ℂ).re = _
  rw [hz,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]

/-- A signed weak double commutator at the primary lapse,
written as the single velocity sandwich using symmetry. -/
def Law (f : Face d) (u : Study R (State μ F)) (v : Ω → Volume) (κ : ℝ) : Prop :=
  ∀ p, realPair (u.velocity f.primary p) (u.F p u.ψ.val) =
    (-3/8:ℝ) * κ * (∫ z, (v z).A (f.primary*(p*p)) * ρ u.ψ.val z ∂μ)

include h in
theorem contact {κ : ℝ} (hx : u.ψ.val ≠ 0) (hk : κ ≠ 0) (ha : ∀ z, 0 < (v z).A f.primary)
    (hs : Law f u v κ) :
    ∃ b > 0, (f.pulses.table u).Contact b := by
  have hp : 0 ≤ᵐ[μ] fun z => (v z).A f.primary * ρ u.ψ.val z :=
    Eventually.of_forall fun z => mul_nonneg (ha z).le (sq_nonneg _)
  have hn : (∫ z, (v z).A f.primary * ρ u.ψ.val z ∂μ) ≠ 0 := by
    intro he
    have hh := (integral_eq_zero_iff_of_nonneg_ae hp (h.read_int _)).mp he
    apply hx
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hh] with z hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (ha z).ne'))
  let Γ : R →+ ℝ := (Position.gamma κ u.ψ.val v h.read_int).comp (AddMonoidHom.mulLeft f.primary)
  have hb : Γ 1 ≠ 0 := by
    change (-3/8:ℝ) * κ * (∫ z, (v z).A (f.primary * 1) * ρ u.ψ.val z ∂μ) ≠ 0
    rw [mul_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hk) hn
  exact ⟨_,abs_pos.mpr hb,f.pulses.contact u (Γ:=Γ) hs⟩

def energy (f : Face d) (a : ℕ) (A : Volume) (k : Index d) :=
  height k ^ a * (A.A (f.waves.c k) ^ 2 + A.A (f.waves.s k) ^ 2)

include h in
theorem mass {a : ℕ} {B : Ω → ℝ}
    (hb : ∀ z (s : Finset (Index d)), ∑ k ∈ s, energy f a (v z) k ≤ B z)
    (hv : Integrable (fun z => B z * ρ u.ψ.val z) μ) :
    (f.pulses.table u).Mass a := by
  let g (k : Index d) z := energy f a (v z) k * ρ u.ψ.val z
  let c := f.waves.c
  let s := f.waves.s
  have he (k : Index d) : g k =ᵐ[μ]
      fun z => height k ^ a * (ρ (u.F (c k) u.ψ.val) z + ρ (u.F (s k) u.ψ.val) z) := by
    filter_upwards [rho_weight (h.mark (c k)),rho_weight (h.mark (s k))] with z h₁ h₂
    simp only [g,energy,h₁,h₂,add_mul,mul_assoc,c,s]
  have hg (k : Index d) : Integrable (g k) μ :=
    (((rho_int _).add (rho_int _)).const_mul _).congr (he k).symm
  have hu (k : Index d) : height k ^ a * power ((f.pulses.table u).mark k) =
      ∫ z, g k z ∂μ := by
    rw [integral_congr_ae (he k),integral_const_mul,integral_add (rho_int _) (rho_int _),
      rho_norm,rho_norm]
    rfl
  unfold Array.Mass
  apply summable_of_sum_le (c:=∫ z, B z * ρ u.ψ.val z ∂μ)
  · exact fun k => mul_nonneg (pow_nonneg (height_pos k).le a) (power_nonneg _)
  intro T
  simp_rw [hu]
  rw [←integral_finset_sum T (f:=g) (fun k _ => hg k)]
  refine integral_mono_of_nonneg ?_ hv ?_
  · exact Eventually.of_forall fun z => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (height_pos k).le _)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
  · refine Eventually.of_forall fun z => ?_
    simp only [g,←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb z T) (sq_nonneg _)

theorem unweighted (f : Face d) (A : Volume) (s : Finset (Index d)) :
    ∑ k ∈ s, energy f 0 A k ≤ 2*A.bound^2 := by
  have hh := A.modes_bound (s.image f.embed)
  rw [Finset.sum_image f.inj.injOn] at hh
  simpa only [energy,pow_zero,one_mul,waves] using hh

include h in
theorem mass_zero (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ) :
    (f.pulses.table u).Mass 0 := by
  apply h.mass (B:=fun z => 2*(v z).bound^2) (fun z => unweighted f (v z))
  simp only [mul_assoc]
  exact hv.const_mul _

end Probe
end Face
end Torus
#print axioms Torus.Face.Probe.bounded
#print axioms Torus.Face.Probe.contact
#print axioms Torus.Face.Probe.mass
#print axioms Torus.Face.Probe.mass_zero
end ADM.LapseShell
