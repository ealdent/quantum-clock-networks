import LapseShellSeries
import LapseShellDomain

/-! # A single two-lapse bracket fails, without differentiating the metric

The volume needs to be spatially L² on ψ and both H_N ψ. The other
coordinate is a single weighted component of v q⁻¹, only on ψ.
-/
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

variable {B : Ω → Volume} {κ β : ℝ}

def Backward (u : Study R (State μ F)) (v : Ω → Volume) : Prop :=
  ∀ N, line.pulses.pulse N → Integrable (fun z => (v z).bound^2 * ρ (u.H N u.ψ) z) μ

theorem divergent (hx : u.ψ.val ≠ 0) (h : Probe line u v)
    (ha : ∀ z, 0 < (v z).A line.primary)
    (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ) (hd : Backward u v)
    (hκ : κ ≠ 0) (hs : Probe.Law line u v κ) (hl : line.pulses.Local u) :
    ¬ Summable (fun n => |line.pulses.combined u (ray n) 0| / ((n:ℝ)+1)) := by
  obtain ⟨b,hb,hb'⟩ := h.contact hx hκ ha hs
  exact line.pulses.divergent u hl
    (cost_summable h (.inl rfl) (hd _ (.inl rfl)))
    (cost_summable h (.inr ⟨0,rfl⟩) (hd _ (.inr ⟨0,rfl⟩))) (h.mass_zero hv) hb hb'

theorem two_weak (hx : u.ψ.val ≠ 0) (h : Probe line u v)
    (ha : ∀ z, 0 < (v z).A line.primary)
    (hv : Integrable (fun z => (v z).bound ^ 2 * ρ u.ψ.val z) μ) (hd : Backward u v)
    (hc : ∀ z, Column (m z) (B z))
    (hb : Integrable (fun z => (B z).bound ^ 2 * ρ u.ψ.val z) μ)
    (hκ : κ ≠ 0) (hs : Probe.Law line u v κ) (hl : line.pulses.Local u)
    (hh : line.Bracket u v m β) : False :=
  divergent hx h ha hv hd hκ hs hl (bracket_series hc hv hb hh)

open Wheeler

def component (z : Q) : R := (1 + cs 0) * ((g z).b 0 0 * (g z).v)

def inverse (z : Q) : Volume where
  A := Smooth.density (component z)
  bound := Motion.L (component z)
  pos := by
    change 0 < avg (1 * component z)
    rw [one_mul]
    have hp (x : Point) : 0 < eval x ((g z).b 0 0) := by
      have hn : (Pi.single 0 (1:ℝ) : I → ℝ) ≠ 0 := by
        intro he
        have hy := congrFun he 0
        simp at hy
      have ht := (inverse_positive z x).2 _ hn
      rw [Matrix.mulVec_single_one,← Pi.single_star,star_one,single_dotProduct,one_mul] at ht
      exact ht
    apply avg_pos_of_point _ _ (0 : Point)
    · rw [component,map_mul,map_mul]
      exact mul_pos line.at_zero (mul_pos (hp _) (g_positive z _))
    · intro x
      rw [component,map_mul,map_mul]
      exact mul_nonneg (line.nonneg x) (mul_pos (hp x) (g_positive z x)).le
  cs p := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Motion.L_cs p (component z)) 2
    rw [sq_abs,mul_pow,Motion.L_sq p,mul_comm (avg _)] at h
    exact h

theorem column_ADM (z : Q) : Column (Smooth.weight z) (inverse z) := by
  intro p
  change avg (p*((1 + cs 0) * ((g z).b 0 0 * (g z).v))) =
    avg (p*(1+cs 0)*((g z).b 0 0 * (g z).v))
  rw [mul_assoc]

/-- Only Λ = 1 + cos x₀ and M = sin x₀ are used. The primary position
moments on H_N ψ are ordinary multiplication domains, with no spatial
derivative and no secondary application of any H. -/
theorem two_positions (σ : Ω → Q) (hx : u.ψ.val ≠ 0)
    (h : Probe line u (Smooth.vol ∘ σ))
    (hv : Available u.ψ.val (fun z => avg ((g (σ z)).v^2)))
    (hd : ∀ N, line.pulses.pulse N →
      Available (u.H N u.ψ) (fun z => avg ((g (σ z)).v^2)))
    (hj : Available u.ψ.val (fun z => avg ((component (σ z))^2)))
    (hκ : κ ≠ 0) (hs : Probe.Law line u (Smooth.vol ∘ σ) κ)
    (hl : line.pulses.Local u)
    (hh : line.Bracket u (Smooth.vol ∘ σ) (Smooth.weight ∘ σ) β) : False := by
  refine two_weak (B:=inverse ∘ σ) hx h (fun z => line.primary_ADM (σ z))
    ?_ ?_ (fun z => column_ADM (σ z)) ?_ hκ hs hl hh
  · change Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ u.ψ.val z) μ
    simp_rw [Motion.L_sq,←sq]
    exact hv.first
  · intro N hN
    change Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ (u.H N u.ψ) z) μ
    simp_rw [Motion.L_sq,←sq]
    exact (hd N hN).first
  · change Integrable (fun z => Motion.L (component (σ z)) ^ 2 * ρ u.ψ.val z) μ
    simp_rw [Motion.L_sq,←sq]
    exact hj.first

end Face
end Torus
#print axioms Torus.Face.divergent
#print axioms Torus.Face.two_weak
#print axioms Torus.Face.two_positions
end ADM.LapseShell
