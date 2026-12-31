import SliceLaunchRate
import TorusAtlasProjectUnits

/-! # Full homogeneous shear velocity of a single kick -/
noncomputable section
namespace ADM.Slice.LaunchRate
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Homogeneous (datum datum_eq Pure)
open Quantum.Motion (Launch)
open TorusSpace (R eval)
open Real (exp)
open scoped Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ : ℝ} {j j₁ j₂ : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open TorusSpace
open TorusModuli (basis basis_pair)
open TorusAtlas (shearUnit)
open TorusAtlas.Homogeneous (initialSpeed signal reading_exact)
open LatticeLift (pair_rate)

theorem speed (q : Launch u a j p T ε γ) (b : Gauge u) (k : Fin 5) :
    u.velocity (γ 0) (shearUnit k) =
      (2*eval 0 (b.N (γ 0))*exp (-(3*s))*p) * (if k=j then 1 else 0) := by
  have hd := q.clock.inside 0 q.clock.start
  obtain ⟨r,hm⟩ := momentum_form hd q.clock.initial
  have ht : pair (basis k) ADM.delta = 0 := (pair_comm _ _).trans (basis_trace k)
  have hN := ((q.clock.pure _ q.clock.start).gauge hd b).1
  rw [← b.velocity hd,TorusAtlas.Project.frame_shear,speed_form hd q.clock.initial,
    pair_sub,pair_mul,pair_add,pair_rate,ht,smul_zero,zero_add,pair_rate,pair_rate,ht,smul_zero,sub_zero,
    pair_sub,pair_mul,ht,mul_zero,sub_zero,pair_rate,hm,pair_add,pair_rate,
    pair_rate,ht,smul_zero,add_zero]
  conv_lhs => rw [hN,smul_mul_assoc,one_mul,map_smul,map_smul,map_smul,map_smul,basis_pair]
  rw [show -(3*s) = -s + -(2*s) by ring,Real.exp_add]
  simp only [smul_eq_mul]
  ring

theorem velocity_pos (q : Launch u a j p T ε γ) :
    0 < u.velocity (γ 0) (shearUnit j) := by
  rw [q.clock.initial]
  exact q.clock.forward

theorem orientation (q : Launch u a j p T ε γ) (b : Gauge u) : c * p < 0 := by
  have hv := velocity_pos q
  rw [speed q b,if_pos rfl,mul_one] at hv
  have hn := b.oriented (γ 0) 0
  have hh : c * p * (2*(eval 0 (b.N (γ 0)))^2*exp (-(3*s))) < 0 := by
    convert mul_neg_of_neg_of_pos hn hv using 1
    ring
  exact neg_of_mul_neg_left hh (by positivity)

theorem initial_signal (q : Launch u a j p T ε γ) (k : Fin 5) :
    signal u γ k 0 = 0 := by
  rw [signal,reading_exact (q.clock.inside 0 q.clock.start),q.clock.initial,datum_eq]
  rfl

theorem slots_ne (q₁ : Launch u a j₁ p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j₂ p₂ T₂ ε₂ γ₂)
    (b : Gauge u) (hneq : j₁ ≠ j₂ ∨ p₁ ≠ p₂) (heq : |p₁| = |p₂|) : j₁ ≠ j₂ := by
  rcases hneq with h | h
  · exact h
  rcases abs_eq_abs.mp heq with hs | hs
  · exact (h hs).elim
  have hn := orientation q₁ b
  rw [hs] at hn
  linarith only [hn,orientation q₂ b]

#print axioms speed
#print axioms orientation
#print axioms initial_signal
#print axioms slots_ne

end ADM.Slice.LaunchRate
