import TorusOrbitBoundEinstein

/-! # The strong-path estimate from an analytic margin -/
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


variable {U₀ : Coord → ℝ}

open TorusAtlas (Gauge gauge_exists read)
open TorusSpace (eval)
open TorusAtlas.Smooth (fold_cell fundamental readout_bound)
open TorusAtlas.Project (readout)
open LatticeAtlas (loss loss_pos)
open TensorForm (K_pos K_ge_one)

open LatticeAtlas (reserve budget coefficient)
open TensorForm (Index)
open TorusAtlas (weakCoord)


def bandFreq : Band → ℝ
  | .inl _ => 1
  | .inr i => siteFreq i

def bandEnvelope : Band → ℝ
  | .inl _ => 1
  | .inr i => envelope (idx i 0)

theorem bandFreq_pos (b : Band) : 0 < bandFreq b := by
  cases b with
  | inl _ => exact one_pos
  | inr i => exact siteFreq_pos i

theorem bandEnvelope_pos (b : Band) : 0 < bandEnvelope b := by
  cases b with
  | inl _ => exact one_pos
  | inr i => exact envelope_pos _

theorem sum_bandFreq (R : Finset Site) :
    bandTotal R (fun b => 1 / (bandFreq b)^4) ≤ 5 + ∑' i, summand i := by
  have he : (∑ g : Fin 5, 1 / bandFreq (.inl g)^4) = 5 := by simp [bandFreq]
  rw [bandTotal,he]
  exact add_le_add_left (summand_sum.sum_le_tsum R (fun i _ => (summand_pos i).le)) _

theorem exponential_cost (hδ : 0 < δ) (m : ℕ) {k : ℝ} (hk : 0 < k) :
    k^m * Real.exp (-(δ*k)) ≤ (Nat.factorial m : ℝ) / δ^m := by
  have hr := Real.pow_div_factorial_le_exp (δ*k) (mul_pos hδ hk).le m
  rw [mul_pow,div_le_iff₀' (by positivity)] at hr
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),mul_comm]
  exact hr

theorem component_tail {k v z g y : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hk : 0 < k) (hb : 0 ≤ B)
    (hv : 0 ≤ v) (hv' : v*g^2 ≤ B*k^2) (hz : |z| ≤ k^n)
    (hy : |y| ≤ B * g * Real.exp (-(δ*k))) :
    (z*y)^2*v ≤ (B^3 * ((Nat.factorial (n+3) : ℝ) / δ^(n+3))^2) * (1/k^4) := by
  have hh := mul_le_mul hz hy (abs_nonneg _) (pow_nonneg hk.le _)
  rw [← abs_mul] at hh
  have hi := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hi
  refine (mul_le_mul_of_nonneg_right hi hv).trans ?_
  have ht := exponential_cost hδ (n+3) hk
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (show 0 ≤ B^3 from by positivity)
  have hq := mul_le_mul_of_nonneg_left hv'
    (show 0 ≤ (k^n * B * Real.exp (-(δ*k)))^2 from sq_nonneg _)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  refine le_trans ?_ hm
  convert mul_le_mul_of_nonneg_right hq (show 0 ≤ k^4 from by positivity) using 1 <;> ring

theorem surplus_envelope {W : Band → ℝ} {v n : Slots}
    (hδ : 0 < δ) (hB : 0 ≤ B) (m : ℕ)
    (hw : ∀ b, |W b| ≤ bandFreq b ^ m)
    (hg : ∀ b, margin v n b * bandEnvelope b ^ 2 ≤ B * bandFreq b ^ 2) :
    ∃ C ≥ 0, ∀ N : Differential,
      (∀ b, magBand N b ≤ B * bandEnvelope b * Real.exp (-(δ * bandFreq b))) →
      ∀ R, bandTotal R (surplus W v n N) ≤ C := by
  let K := B^3 * ((Nat.factorial (m+3) : ℝ) / δ^(m+3))^2
  have hk : 0 ≤ K := by unfold K; positivity
  have ht : 0 ≤ ∑' i, summand i := tsum_nonneg (fun i => (summand_pos i).le)
  refine ⟨K*(5+∑' i, summand i),by positivity,fun N hN R => ?_⟩
  let f := fun b => 1 / bandFreq b^4
  have hh (b : Band) : surplus W v n N b ≤ K * f b :=
    component_tail hδ (bandFreq_pos b) hB (margin_nonneg _ _ b)
      (hg b) (hw b) ((abs_of_nonneg (magBand_nonneg N b)).le.trans (hN b))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bandFreq R) hk)
  rw [bandTotal,bandTotal,mul_add,Finset.mul_sum,Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun g _ => hh (.inl g))
    (Finset.sum_le_sum fun i _ => hh (.inr i))

#print axioms surplus_envelope
end ADM.Quantum.Osgood
