import SliceWeylLine
import SliceWeylReserve
import SliceWeylWitness

/-! # The two encoded arms of a six-carrier neutral experiment -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Crossover
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open Branch.Coherent (select select_apply select_projection)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- One quantum of the unit wave in polarization zero. -/
def first : Occ := {code (unitWave 0,0)}

def δ (R : ℕ) : ℝ := Real.sqrt ((R:ℝ)^2 + 1) - R

theorem positive (R : ℕ) : 0 < δ R := by
  rw [δ,sub_pos]
  exact (Real.lt_sqrt (by positivity)).mpr (by linarith)

theorem bill_first (R : ℕ) : Reserve.bill R (unitWave 0) = δ R := by
  simp [Reserve.bill,Fin.sum_univ_three,unitWave,δ,Real.sqrt_sq]
  ring

theorem width_first : Reserve.width (unitWave 0) ≤ 1 := by
  apply Reserve.width_le
  intro i
  simp only [unitWave]
  split <;> simp

theorem first_ne_zero : first ≠ 0 := by simp [first]

theorem first_nonzero : ¬ HasZero first := by
  rintro ⟨k,hk,hz⟩
  rw [Multiset.mem_singleton.mp hk,code.symm_apply_apply] at hz
  exact unitWave_ne 0 hz

theorem charge_first : charge first = unitWave 0 := by simp [charge,first]

theorem total_first : total first = 1 := by simp [total,first,unitWave_freq]

theorem raised {R : ℕ} (hR : 1 < R) :
    total (Reserve.encode R first) = 1 + 6*(R:ℝ) + δ R := by
  rw [first,Reserve.total_single (unitWave 0,0) (width_first.trans_lt hR)]
  rw [unitWave_freq,bill_first]

theorem gap {R : ℕ} (hR : 1 < R) :
    total (Reserve.encode R first) - total (Reserve.encode R 0) = 1 + δ R := by
  rw [raised hR,Reserve.total_zero R (Nat.zero_lt_of_lt hR)]
  ring

theorem delta_zero : Tendsto δ atTop (𝓝 0) := by
  refine (Reserve.cost_limit first).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with R hR
  rw [raised hR,total_first]
  ring

theorem scaled : Tendsto (fun R : ℕ => (R:ℝ) * δ R) atTop (𝓝 (1/2)) := by
  have h := Reserve.cost_scaled first
  rw [charge_first,← Parity.omega_sq,unitWave_freq,one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with R hR
  rw [raised hR,total_first]
  ring

/-- The physical arm with six carriers. -/
def base (R : ℕ) : Space :=
  Line.atom (Reserve.encode R 0) (mt (Reserve.encode_hasZero R 0).mp (by simp [HasZero]))

/-- The physical arm with six carriers and the signal quantum. -/
def signal (R : ℕ) : Space :=
  Line.atom (Reserve.encode R first) (mt (Reserve.encode_hasZero R first).mp first_nonzero)

theorem base_fixed (R : ℕ) : toAmbient (base R) ∈ neutral :=
  Line.atom_neutral _ (Reserve.encode_charge _ _)

theorem signal_fixed (R : ℕ) : toAmbient (signal R) ∈ neutral :=
  Line.atom_neutral _ (Reserve.encode_charge _ _)

theorem base_flow (R : ℕ) (t : ℝ) :
    flow t (base R) = phase (-(total (Reserve.encode R 0) * t)) • base R :=
  Line.atom_flow _ _

theorem signal_flow (R : ℕ) (t : ℝ) :
    flow t (signal R) = phase (-(total (Reserve.encode R first) * t)) • signal R :=
  Line.atom_flow _ _

theorem distinct (R : ℕ) : Reserve.encode R first ≠ Reserve.encode R 0 :=
  fun he => first_ne_zero (Reserve.encode_injective R he)

/-- Equal weights with a common global phase. -/
def state (R : ℕ) : Space := ((1 + Complex.I)/2) • (base R + signal R)

def detector (R : ℕ) : Pair.Op Space := select (state R)

theorem physical (R : ℕ) : toAmbient (state R) ∈ neutral := by
  rw [state,map_smul,map_add]
  exact neutral.smul_mem _ (neutral.add_mem (base_fixed R) (signal_fixed R))

theorem normalized (R : ℕ) : ‖state R‖ = 1 := by
  have hs : ⟪state R,state R⟫_ℂ = 1 := by
    rw [state,inner_smul_left,inner_smul_right]
    simp only [base,signal,inner_add_left,inner_add_right,Line.atom_inner,
      if_neg (distinct R),if_neg (distinct R).symm,map_div₀,map_add,map_one,
      Complex.conj_I,map_ofNat,ite_true,add_zero,zero_add]
    linear_combination (-1/2:ℂ) * Complex.I_mul_I
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),hs]
  simp

theorem projection (R : ℕ) : IsStarProjection (detector R) := select_projection (normalized R)

#print axioms gap
#print axioms delta_zero
#print axioms scaled
#print axioms physical
#print axioms normalized
#print axioms projection
end ADM.Slice.Tidal.Fock.Crossover
