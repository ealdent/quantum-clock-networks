import ConformalNormalForce

/-! # Matter terms in the trace force

The scalar gradient term has the same metric weight as curvature.
Its response to a conformal variation has no derivative of the
smearing. This is the condition used by both polarizations.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open HJ NormalField


def localPart (u : Interaction) (Λ : ℝ) : L := metric.v * (constR L (2*Λ) + u.val)
def matterGradient : L :=
  half L * (metric.v * metric.normGrad (Interaction.const 0).localState.rest)
def remainder (u : Interaction) (Λ : ℝ) : L := 3 * localPart u Λ + 2 * matterGradient

theorem energy_parts (u : Interaction) (Λ : ℝ) :
    energyDensity u Λ = localPart u Λ + matterGradient - curvature := by
  have e : energyDensity u Λ + curvature = localPart u Λ + matterGradient :=
    energy_split u Λ
  rw [← e]
  ring

theorem Z_localPart (f : L) (u : Interaction) (Λ : ℝ) :
    Z f (localPart u Λ) = 3 * f * localPart u Λ := by
  rw [localPart,Z_mul,Z_v,map_add,Z_const,Z_interaction]
  ring

theorem Z_normGrad (f : L) (u : Interaction) :
    Z f (metric.normGrad u.localState.rest) = (-(2 * f)) * metric.normGrad u.localState.rest := by
  simp only [Metric.normGrad,Interaction.localState,State.rest,pair,outer,grad,
    map_sum,Z_mul,Z_b,Z_space,Z_scalar,map_zero,mul_zero,zero_mul,add_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Z_matterGradient (f : L) : Z f matterGradient = f * matterGradient := by
  have h : Z f (half L) = 0 := Z_const f (1/2)
  rw [matterGradient,Z_mul,h,Z_mul,Z_v,Z_normGrad]
  ring

theorem noGrad_remainder (u : Interaction) (Λ : ℝ) : NoGrad (remainder u Λ) := by
  have d (f : L) : Z f 3 = 0 := by simpa only [constR,map_ofNat] using Z_const f 3
  intro f
  simp only [remainder,map_add,Z_mul,Z_two,d,Z_localPart,Z_matterGradient]
  ring

private theorem force_calc {A : Type} [CommRing A] [Algebra ℝ A] (a b c : A) :
    (1/2:ℝ) • (3*a+b-c) + (3/2:ℝ) • (a+b-c) = 3*a+2*b-2*c := by
  have s : algebraMap ℝ A (3/2) = 3 * half A := by
    rw [half,show (3/2:ℝ) = 3 * (1/2) by ring,map_mul,map_ofNat]
  rw [Algebra.smul_def,Algebra.smul_def,s]
  change half A * _ + _ = _
  linear_combination (3*a + 2*b - 2*c) * (two_half (R := A))

theorem traced_parts (u : Interaction) (Λ : ℝ) (b : L) (hb : Z 1 b = b) :
    traced (localPart u Λ + b - curvature) = 3*localPart u Λ + 2*b - 2*curvature := by
  have h : Z 1 curvature = curvature := by rw [Z_curvature,lap_one]; ring
  rw [traced,Z_sub,map_add,Z_localPart,mul_one,h,hb]
  exact force_calc (localPart u Λ) b curvature

theorem trace_energy (u : Interaction) (Λ : ℝ) :
    traced (energyDensity u Λ) = remainder u Λ - 2 * curvature := by
  rw [energy_parts,remainder,traced_parts _ _ _ (by rw [Z_matterGradient,one_mul])]

theorem normal_force (u : Interaction) (Λ : ℝ) :
    (-2:ℂ) • move (move (H u Λ 1) (mult metric.v)) (H u Λ 1) + (3/2:ℂ) • H u Λ 1 =
      mult (remainder u Λ - 2*curvature) := by
  rw [← force,force_energy,trace_energy]

theorem normal_extract (u : Interaction) (Λ : ℝ) :
    extract (remainder u Λ - 2*curvature) = -(8 * gradient) := by
  rw [extract_eq,polar_force _ _ (noGrad_remainder u Λ),gradient]

theorem normal_mix (u : Interaction) (Λ : ℝ) :
    mix (remainder u Λ - 2*curvature) = -(8 * cross) := by
  rw [mix_eq,polar_force _ _ (noGrad_remainder u Λ),cross]

#print axioms energy_parts
#print axioms Z_localPart
#print axioms Z_normGrad
#print axioms Z_matterGradient
#print axioms noGrad_remainder
#print axioms traced_parts
#print axioms trace_energy
#print axioms normal_force
#print axioms normal_extract
#print axioms normal_mix
end ADM.Quantum.Conformal
