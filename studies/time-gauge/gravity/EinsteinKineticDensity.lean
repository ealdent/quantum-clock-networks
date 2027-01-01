import EinsteinKineticExtrinsic

/-! The kinetic and cosmological terms including the first potentially
relevant lapse and shift changes. Here Λ = 3 H². -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def density (H : ℝ) (h k : Tensor R) (n : ℝ → R) (X : ℝ → Vec R) (t : ℝ) :=
  (g (lift h t)).v * (invLapse n t * kinetic (E H h k X t) - T (6*H^2) * lapse n t)

def second (H : ℝ) (h k : Tensor R) (n : ℝ → R) (X : ℝ → Vec R) (t : ℝ) :=
  T (-12*H^2) * volumeTail h t +
  T (-6*H^2) * (weight h n t * (T t ^ 2 * (n t * n t))) +
  T (-2*H) * (weight h n t * expansion h k X t) +
  T (1/4) * (weight h n t * kinetic (tangent h k X t))

/-- The leftover lapse dependence of the homogeneous terms is
quadratic in N−1, since N+1/N−2=(N−1)²/N. -/
theorem background_identity {S : Type} [CommRing S] (v w r y z H u θ K : S)
    (hw : w * (1 + r*y) = 1) (hv : v = 1 + r*z) :
    v * (w * (-6 * H^2 - 2*H*r*θ + u*r*K) - 6*H^2 * (1+r*y)) =
    -12*H^2 + r * (-12*H^2 * z + -6*H^2 * (v*w*(r*(y*y))) +
      -2*H * (v*w*θ) + u*(v*w*K)) := by
  rw [hv]
  linear_combination -6 * (1+r*z) * H^2 * (1-r*y) * hw

theorem T_quarter : T (1/4) = half R ^ 2 := by
  rw [T,half,← map_pow]
  norm_num

variable {h k : Tensor R} {n : ℝ → R} {n' : R} {X : ℝ → Vec R} {x : Vec R}

theorem density_factor (H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (X : ℝ → Vec R) :
    ∀ᶠ t in 𝓝 (0:ℝ), density H h k n X t =
      T (-12*H^2) + T t ^ 2 * second H h k n X t := by
  filter_upwards [volume_factor hh,lapse_inverse hn,E_kinetic H hh hk X] with t hv hi he
  rw [density,he,second,T_quarter]
  simp only [T,map_mul,map_neg,map_ofNat,map_pow,weight,lapse]
  exact background_identity _ _ _ _ _ _ _ _ _ hi hv

theorem second_stationary (H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) : Stationary (second H h k n X) := by
  have a := (Stationary.zero (volumeTail_jet hh)).scale (-12*H^2)
  have q : JetVariation (fun t => T t ^ 2 * (n t * n t)) 0 := by
    simpa using T_square_jet.mul (hn.mul hn)
  have b := ((Stationary.zero q).weighted hh hn).scale (-6*H^2)
  have c := ((expansion_mean hh k hx).2.weighted hh hn).scale (-2*H)
  have d := ((kinetic_stationary hh hk hx).weighted hh hn).scale (1/4)
  exact ((a.add b).add c).add d

theorem second_zero (H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k) (n : ℝ → R)
    (hx : VecJet X x) : avg (second H h k n X 0) = avg (pair k k) / 4 := by
  rw [second,volumeTail_zero hh,T_zero,weight_zero,tangent_zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,one_mul,
    zero_add,map_add,avg_T,(expansion_mean hh k hx).1,kinetic,trace_pair _ _ hk.symm,zero_trace hk,
    sub_zero]
  ring

#print axioms background_identity
#print axioms density_factor
#print axioms second_stationary
#print axioms second_zero
end ADM.Quantum.EinsteinKinetic
