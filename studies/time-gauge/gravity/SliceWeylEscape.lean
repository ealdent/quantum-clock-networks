import SliceWeylEscapeBound
import SliceWeylLine
import SliceWeylWitness

/-! # Neutrality forces an energy cost for finite-interval simulation of the full wave evolution. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Escape
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open MeasureTheory
open scoped InnerProduct Real
variable {a E T b : ℝ} {μ ν : Occ} {v w : Space}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

variable {ι : Type*} {l : Filter ι} {d : ℝ} {e : ι → ℝ}

theorem one_tendsto {x y : ι → Space} (hT : 0 < T) (hd : Forbidden d)
    (he : Tendsto e l (𝓝 0)) (hc : ∀ᶠ i in l, Clock T d (e i) (x i) (y i))
    (μ : Occ) : Tendsto (fun i => ‖incl (x i) μ‖) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := one_bound hT hd μ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) (show Tendsto (fun i => C * e i) l (𝓝 0) by
      simpa using he.const_mul C)
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · exact hc.mono (fun _ hi => hC hi)

theorem both_escape {x y : ι → Space} (hT : 0 < T) (hd : Forbidden d)
    (he : Tendsto e l (𝓝 0)) (hc : ∀ᶠ i in l, Clock T d (e i) (x i) (y i))
    (B : ℝ) :
    Tendsto (fun i => Low.weight B (x i)) l (𝓝 0) ∧
    Tendsto (fun i => Low.weight B (y i)) l (𝓝 0) :=
  ⟨Low.weight_tendsto_zero B (fun μ _ => one_tendsto hT hd he hc μ),
   Low.weight_tendsto_zero B (fun μ _ =>
     one_tendsto hT hd.neg he (hc.mono fun _ h => h.symm) μ)⟩

theorem both_energy {x y : ι → ↥(GroupLaw.domain flow)} (hT : 0 < T) (hd : Forbidden d)
    (he : Tendsto e l (𝓝 0))
    (hc : ∀ᶠ i in l, Clock T d (e i) (x i).val (y i).val) :
    Tendsto (fun i => (⟪(x i).val,GroupLaw.energy flow (x i)⟫_ℂ).re) l atTop ∧
    Tendsto (fun i => (⟪(y i).val,GroupLaw.energy flow (y i)⟫_ℂ).re) l atTop :=
  ⟨Low.energy_tendsto_atTop (hc.mono (fun _ h => h.v_unit))
     (fun μ _ => one_tendsto hT hd he hc μ),
   Low.energy_tendsto_atTop (hc.mono (fun _ h => h.w_unit))
     (fun μ _ => one_tendsto hT hd.neg he (hc.mono fun _ h => h.symm) μ)⟩

def single : Occ := {code (unitWave 0,0)}

theorem single_live : ¬ HasZero single := by simp [HasZero,single,unitWave_ne]

theorem single_energy : total single = 1 := by simp [total,single,unitWave_freq]

def tick := Line.atom single single_live

theorem tick_norm : ‖tick‖ = 1 := by
  have h : ⟪tick,tick⟫_ℂ = 1 := by rw [tick,Line.atom_inner,if_pos rfl]
  have e := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at e
  change ((↑‖tick‖ : ℂ)^2).re = (1:ℂ).re at e
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re] at e
  nlinarith [norm_nonneg tick]

theorem tick_flow (t : ℝ) : flow t tick = tone 1 t • tick := by
  rw [tick,Line.atom_flow,single_energy,tone]

/-- Only two input vectors have to be simulated. The common scalar is unrestricted. -/
theorem clock_of_simulation (J : Space →ₗᵢ[ℂ] Space)
    (hn : ∀ x, toAmbient (J x) ∈ neutral) (z : ℝ → ℂ)
    (hs : ∀ t ∈ Icc (0:ℝ) T, ∀ x ∈ ({embed ground,tick} : Set Space),
      ‖flow t (J x) - z t • J (flow t x)‖ ≤ b) :
    Clock T 1 b (J (embed ground)) (J tick) := by
  refine ⟨by rw [J.norm_map,ground_norm],by rw [J.norm_map,tick_norm],hn _,hn _,z,?_⟩
  intro t ht
  constructor
  · have h := hs t ht (embed ground) (by simp)
    rwa [(ground_fixed t 0).1] at h
  · have h := hs t ht tick (by simp)
    rwa [tick_flow,map_smul,smul_smul] at h

theorem no_isometry (hT : 0 < T) (J : Space →ₗᵢ[ℂ] Space)
    (hn : ∀ x, toAmbient (J x) ∈ neutral) (z : ℝ → ℂ)
    (hs : ∀ t ∈ Icc (0:ℝ) T, ∀ x, flow t (J x) = z t • J (flow t x)) : False := by
  apply no_exact hT unit_forbidden (clock_of_simulation J hn z ?_)
  intro t ht x _
  rw [hs t ht,sub_self,norm_zero]

#print axioms one_tendsto
#print axioms both_escape
#print axioms both_energy
#print axioms single_live
#print axioms single_energy
#print axioms tick_norm
#print axioms tick_flow
#print axioms clock_of_simulation
#print axioms no_isometry

end Tidal.Fock.Escape

end ADM.Slice
