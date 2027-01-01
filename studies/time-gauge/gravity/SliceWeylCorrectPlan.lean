import SliceWeylCorrectSelect

/-! # The selected family yields a single physical encoding scheme. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve.Diagonal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 250000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

def diagonal (f : ℕ → Lift.Scheme) : Lift.Scheme where
  occupation R := f R R
  extra R := (f R).extra R
  fee R := (f R).fee R

theorem diagonal_eq (f : ℕ → Lift.Scheme) (R : ℕ) (μ : Occ) :
    Lift.relative (diagonal f) R μ = Lift.relative (f R) R μ := rfl

theorem diagonal_reserve (f : ℕ → Lift.Scheme) (hf : ∀ R, Lift.Reserve (f R))
    (hl : ∀ μ, Tendsto (fun R => Lift.relative (f R) R μ) atTop (𝓝 (total μ))) :
    Lift.Reserve (diagonal f) where
  inj R := (hf R).inj R
  zero R := (hf R).zero R
  charge R := (hf R).charge R
  count R := (hf R).count R
  limit := hl

def program := diagonal (fun R => family (stage R))

theorem relative_eq (R : ℕ) (μ : Occ) :
    Lift.relative program R μ = Lift.relative (family (stage R)) R μ :=
  diagonal_eq (fun i => family (stage i)) R μ

private theorem rate {N : ℕ} (hj : 1 ≤ N) {R : ℕ} (hu : 1 ≤ R)
    {b x : ℝ} (hb : 0 < b) (hr : 1/b < (R:ℝ)) (hh : (R:ℝ)^(4*N)*|x| ≤ 1) :
    |x| < b := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hu
  have hl : (R:ℝ) ≤ (R:ℝ)^(4*N) := le_self_pow₀ h1 (by omega)
  have he := (mul_le_mul_of_nonneg_right hl (abs_nonneg x)).trans hh
  exact (mul_lt_mul_iff_right₀ (show (0:ℝ) < R by linarith)).mp
    (he.trans_lt ((div_lt_iff₀ hb).mp hr))

theorem frequency_limit (μ : Occ) :
    Tendsto (fun R => Lift.relative (family (stage R)) R μ) atTop (𝓝 (total μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro b hb
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (1/b))
  filter_upwards [growing.eventually (covers μ),selected,hn,eventually_ge_atTop 1,
    growing.eventually (eventually_ge_atTop 1)] with R hm hR hr hu hj
  rw [Real.dist_eq]
  exact rate hj hu hb hr (hR μ hm).2

theorem reference : Lift.Reserve program :=
  diagonal_reserve (fun i => family (stage i)) (fun i => valid (stage i)) frequency_limit

#print axioms diagonal_eq
#print axioms diagonal_reserve
#print axioms relative_eq
#print axioms frequency_limit
#print axioms reference

end Tidal.Fock.Reserve.Diagonal

end ADM.Slice
