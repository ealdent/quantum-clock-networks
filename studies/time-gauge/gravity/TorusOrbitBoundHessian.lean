import TorusOrbitBoundFinal

/-! # The true Hessian of the deparametrized Hamiltonian -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}

open TorusAtlas.Clip (compact_subset domain_iff)
variable {r : ℝ} {z y : ChartState} {Z : ℝ → ChartState}


def weakClock (u : Atlas s c) (y : ChartState) : ℝ := (-4/c) * u.hw y

def weakMatrix (u : Atlas s c) := fderiv ℝ (fderiv ℝ (weakClock u))

theorem weakClock_smooth (hz : Ball s u.t z) : ContDiffAt ℝ 4 (weakClock u) z :=
  contDiffAt_const.mul ((u.analytic_hw hz).contDiffAt)

theorem quadratic_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : X → ℝ} {v z : X → X} {d : X}
    (hk : ContDiffAt ℝ 4 k (z d)) (hz : ContDiffAt ℝ 2 z d) (hv : ContDiffAt ℝ 2 v d) :
    ContDiffAt ℝ 2 (fun y => fderiv ℝ (fderiv ℝ k) (z y) (v y) (v y)) d :=
  ((((hk.fderiv_right (m:=3) (by norm_num)).fderiv_right (m:=2) (by norm_num)).comp d hz).clm_apply hv).clm_apply hv

theorem weakMatrix_symm (hz : Ball s u.t z) (v l : ChartState) :
    weakMatrix u z v l = weakMatrix u z l v :=
  (weakClock_smooth hz).isSymmSndFDerivAt (by norm_num) v l

theorem jet_eq_weak (hz : Ball s u.t z) :
    clockJet u z = (fderiv ℝ (weakClock u) (weaken z)).comp weaken := by
  have h := (u.analytic_hw hz.relaxed).differentiableAt.hasFDerivAt
  have hh : HasFDerivAt (weakClock u) ((-4/c) • fderiv ℝ u.hw (weaken z)) (weaken z) :=
    h.const_mul _
  have hv : HasFDerivAt u.H ((fderiv ℝ u.hw (weaken z)).comp weaken) z :=
    h.comp z weaken.hasFDerivAt
  rw [clockJet,hv.fderiv,hh.fderiv]
  rfl

theorem clockJet_smooth (hz : Ball s u.t z) : ContDiffAt ℝ 2 (clockJet u) z :=
  contDiffAt_const.smul (((u.analytic_H hz).contDiffAt (n:=3)).fderiv_right (by norm_num))

theorem chart_direction (d v : ChartState) :
    HasDerivAt (fun t : ℝ => d + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add d

theorem jet_direction (hz : Ball s u.t z) (d : ChartState) :
    HasDerivAt (fun t : ℝ => clockJet u (z+t • (d-z))) (linearTerm u z d) 0 :=
  ((clockJet_smooth hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (chart_direction _ _) (by simp)

theorem linearTerm_eq_weak (hz : Ball s u.t z) (d : ChartState) :
    linearTerm u z d = (weakMatrix u (weaken z) (weaken (d-z))).comp weaken := by
  have h₁ : HasDerivAt (fun t : ℝ => weaken (z+t • (d-z))) (weaken (d-z)) 0 :=
    weaken.hasFDerivAt.comp_hasDerivAt _ (chart_direction _ _)
  have h₂ : HasDerivAt (fun t : ℝ =>
      fderiv ℝ (weakClock u) (weaken (z+t • (d-z))))
      (weakMatrix u (weaken z) (weaken (d-z))) 0 :=
    (((weakClock_smooth hz.relaxed).fderiv_right (m:=3) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h₁ (by simp)
  have h₃ := h₂.clm_comp (hasDerivAt_const (0:ℝ) weaken)
  simp only [ContinuousLinearMap.comp_zero,add_zero] at h₃
  refine (jet_direction hz d).unique (h₃.congr_of_eventuallyEq ?_)
  have h₄ := (chart_direction z (d-z)).continuousAt
  have hp : ∀ᶠ t : ℝ in 𝓝 0, Ball s u.t (z+t • (d-z)) :=
    h₄.eventually (by simpa only [zero_smul,add_zero] using hz.nhds)
  exact hp.mono fun t ht => jet_eq_weak ht

#print axioms weakMatrix_symm
#print axioms linearTerm_eq_weak
end ADM.Quantum.Osgood
