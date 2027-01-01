import TorusChargeLawRecovery
import TorusChargeLawAlgebra

/-! # Transport by any isometry regular in all directions -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
open Filter Set TorusSpace Sector
open LatticeCharge (Site)
open TorusAtlas.Clip.Defect
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {s c a T : ℝ} {u : Atlas s c} {ha : Window u a}
variable {ψ φ : ℝ → ↥neutral} {U : ℝ → End}

structure Carries (U : ℝ → End) (ψ φ : ℝ → ↥neutral) : Prop where
  regular : ∀ j, Regular j U
  iso : ∀ h x, ‖U h x‖ = ‖x‖
  send : ∀ᶠ h in 𝓝[>] (0 : ℝ), U h (ψ h) = φ h

theorem of_moves (hm : ∀ᶠ h in 𝓝[>] (0 : ℝ), Moves ha T h (ψ h) (φ h)) :
    ∃ U, Carries U ψ φ := by
  obtain ⟨_,_,b₀,ρ₀,_⟩ := hm.exists
  letI : Nonempty ScaleTT.Frame := ⟨b₀⟩
  letI : Nonempty TorusQuantum.Width := ⟨ρ₀⟩
  choose! b ρ J κ r t ht hs using
    fun h (hh : Moves ha T h (ψ h) (φ h)) => hh.2
  exact ⟨fun h => (evolution (b h) (ρ h) ha (J h)).U (κ h/h) (r h) (t h),
    fun j => Regular.motion j ha b ρ J κ r t (hm.mono ht),
    fun _ _ => TorusUnitary.Path.U_norm ..,hm.mono hs⟩

theorem average_eq {p : Finset Site × ℝ} {P : End} {g : (I → ℝ) → ℝ}
    (hP : ∀ (x : ↥neutral) μ, (P x).val μ = (g (tail p μ) : ℂ) * x.val μ)
    (ψ : ℝ → ↥neutral) :
    average g ψ p = (⟪ψ p.2,P (ψ p.2)⟫_ℂ).re := by
  let x := ψ p.2
  refine HasSum.tsum_eq ((Complex.reCLM.hasSum
    (lp.hasSum_inner (𝕜:=ℂ) x.val (P x).val)).congr_fun fun μ => ?_)
  change ‖x.val μ‖^2 * g (tail p μ) = (⟪x.val μ,(P x).val μ⟫_ℂ).re
  rw [RCLike.inner_apply,hP,mul_comm (g (tail p μ) : ℂ),mul_right_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]

theorem expectation_bound (P V : End) (hv : ∀ x, ‖V x‖ = ‖x‖)
    {x : ↥neutral} (hx : ‖x‖ = 1) :
    |(⟪x,P x⟫_ℂ).re - (⟪V x,P (V x)⟫_ℂ).re| ≤ ‖P * V - V * P‖ := by
  let W : ↥neutral →ₗᵢ[ℂ] ↥neutral := ⟨V.toLinearMap,hv⟩
  have he : ⟪V x,V (P x)⟫_ℂ = ⟪x,P x⟫_ℂ := W.inner_map_map x (P x)
  rw [abs_sub_comm,← he,← Complex.sub_re,← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hv,hx,one_mul]
  exact ((P * V - V * P).le_opNorm x).trans_eq (by rw [hx,mul_one])

theorem Carries.averages (hu : Carries U ψ φ) (hx : ∀ h > 0, ‖ψ h‖ = 1)
    {g : C(I → ℝ, ℝ)} (hg : g ∈ algebra) :
    Tendsto (fun p => average g ψ p - average g φ p) limitFilter (𝓝 0) := by
  obtain ⟨P,_,_,_,hP,hc⟩ := hg
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hc U hu.regular)
  filter_upwards [small_h.eventually hu.send,small_h.eventually self_mem_nhdsWithin] with p hp hh
  rw [Real.norm_eq_abs,average_eq (p:=p) (g:=g) (hP p),average_eq (p:=p) (g:=g) (hP p),← hp]
  exact expectation_bound (P p) (U p.2) (hu.iso p.2) (hx p.2 hh)

#print axioms of_moves
#print axioms average_eq
#print axioms expectation_bound
#print axioms Carries.averages

end ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
