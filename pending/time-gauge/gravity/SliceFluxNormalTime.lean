import SliceFluxNormalAdvect

/-! # Time and space components of the moving-mark commutator -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


def shift (T W M N : R) : Vec R :=
  fun i => ∑ j, up T W i j * (N * chart.d j M - M * chart.d j N)

theorem shift_eq (T W M N : R) (i : I) :
    shift T W M N i = W^2 * (covector M N i + invRoot T^2 * normal T i *
      contraction (normal T) (covector M N)) :=
  up_contract T W i (covector M N)

theorem adv_shift (h : Spacelike T) (W M N : R) :
    adv (shift T W M N) T = W^2 * invRoot T^2 *
      contraction (normal T) (covector M N) := by
  let c := contraction (normal T) (covector M N)
  have he (i : I) : shift T W M N i * chart.d i T =
      W^2 * (normal T i * covector M N i) +
        (W^2 * invRoot T^2 * c) * (normal T i)^2 := by
    rw [shift_eq]
    change W^2 * (covector M N i + invRoot T^2 * normal T i * c) * normal T i = _
    ring
  rw [adv]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  change W^2 * c + W^2 * invRoot T^2 * c * mag (normal T) = W^2 * invRoot T^2 * c
  calc
    _ = W^2 * invRoot T^2 * c + W^2 * c * (1 - gap T * invRoot T^2) := by
      rw [gap]
      ring
    _ = _ := by rw [cancel_sq h]; ring

def dTime (T W W' M N : R) :=
  dTemporal T W W' M * N - temporal T W * adv (v T W M) N

theorem material_time (T W W' M N : R) :
    dTime T W W' M N + adv (v T W M) (temporal T W * N) =
      dTemporal T W W' M * N + temporal T W * M * adv (normal T) (temporal T W) * N := by
  rw [dTime,adv_mul,adv_v,adv_v]
  ring

theorem time (h : Spacelike T) (W W' M N : R) :
    dTime T W W' M N + adv (v T W M) (temporal T W * N) -
      (dTime T W W' N M + adv (v T W N) (temporal T W * M)) =
      adv (shift T W M N) T := by
  rw [material_time,material_time,adv_shift h,contraction_covector,← factors h]
  simp only [dTemporal,b,adv_mul,temporal]
  ring

variable {W W' M N : R} {U A J : ℝ → R} {ψ : ℝ → Point → Point}

theorem Tangent.time_jet (q : Tangent T W W' M N U A J) (h : Spacelike T) :
    JetVariation (fun s => (marked (U s) (A s) (J s)).1) (dTime T W W' M N) := by
  have hu : Spacelike (U 0) := by rw [q.graph]; exact h
  have hp := (q.scaleJet.mul (invRoot_jet hu q.graphJet)).mul q.lapseJet
  rw [q.graph,q.scale,q.lapse] at hp
  have he : JetVariation (fun s => temporal (U s) (A s) * J s) (dTime T W W' M N) := by
    convert hp using 1
    unfold dTime dTemporal temporal
    ring
  apply he.congr
  filter_upwards [jet_space hu q.graphJet] with s hs
  exact (marked_time hs _ _).symm

theorem Tangent.time_rate (q : Tangent T W W' M N U A J)
    (h : Spacelike T) (hq : Tracks (v T W M) ψ) (x : Point) :
    HasDerivAt (fun s => eval (ψ s x) (marked (U s) (A s) (J s)).1)
      (eval x (dTime T W W' M N + adv (v T W M) (temporal T W * N))) 0 := by
  simpa only [q.graph,q.scale,q.lapse,marked_time h] using
    material_deriv (q.time_jet h).base (hq.start x) (hq.tangent x)

theorem Tangent.spatial_rate (q : Tangent T W W' M N U A J)
    (h : Spacelike T) (hq : Tracks (v T W M) ψ) (x : Point) (i : I) :
    HasDerivAt (fun s => eval (ψ s x) (v (U s) (A s) (J s) i))
      (eval x (dv T W W' M N i + adv (v T W M) (v T W N i))) 0 := by
  simpa only [q.graph,q.scale,q.lapse] using
    material_deriv (q.spatial_jet h i).base (hq.start x) (hq.tangent x)

#print axioms adv_shift
#print axioms time
#print axioms Tangent.time_rate
#print axioms Tangent.spatial_rate
end ADM.Slice.GraphFlux.ProperNormal
