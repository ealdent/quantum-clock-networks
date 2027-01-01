import SliceFluxSmallEnergy

/-! # A graph independent bound for the quantum field at fixed occupation -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Core)

def energyRoot (T : R) (F : Data) := Real.sqrt (flux T F F)

theorem weighted_mode (h : Spacelike T) (n : ℕ) (F : Data) (i : Index) :
    ν i ^ (2*n) * |coefficient T i F| ≤ energyRoot T ((twiceAdvance T)^[n] F) := by
  induction n generalizing F with
  | zero =>
    have hb := bessel h {i} F
    rw [Finset.sum_singleton] at hb
    simp only [mul_zero,pow_zero,one_mul,Function.iterate_zero_apply,energyRoot]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (coefficient T i F)])
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,mul_assoc,Function.iterate_succ_apply]
    specialize ih (twiceAdvance T F)
    simp only [twiceAdvance,advance_eq h,second,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg (freq i.1.val.1))] at ih
    simpa only [twiceAdvance,advance_eq h,ν] using ih

theorem action_bound (x : Core) :
    ∃ C : ℝ, ∀ {U : R}, Spacelike U → ∀ F,
      ‖action U F x‖ ≤ C * energyRoot U ((twiceAdvance U)^[3] F) := by
  obtain ⟨B,hb,hn⟩ := quantumTerm_bound x
  let u : Label → ℝ := fun m => 1 / freq m.val.1 ^ 4
  have hi : Function.Injective (fun m : Label => (m,false)) := fun _ _ e => congrArg Prod.fst e
  have hs : Summable u := by simpa only [Function.comp_def,ν] using fourth.comp_injective hi
  refine ⟨B * 4 * ∑' m, u m, ?_⟩
  intro U h F
  let E := energyRoot U ((twiceAdvance U)^[3] F)
  have hm (m : Label) : ‖quantumTerm (creator U F) m x‖ ≤ B * (4 * E) * u m := by
    apply (hn _ _).trans
    rw [creator_val,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (amplitude_bound (a:=fun i => coefficient U i F) (weighted_mode h 3 F) m) hb
  have ht := hs.mul_left (B * (4 * E))
  refine (norm_tsum_le_tsum_norm (ht.of_nonneg_of_le (fun _ => norm_nonneg _) hm)).trans ?_
  refine (Summable.tsum_le_tsum hm (ht.of_nonneg_of_le (fun _ => norm_nonneg _) hm) ht).trans_eq ?_
  rw [tsum_mul_left]
  dsimp only [E]
  ring
#print axioms weighted_mode
#print axioms action_bound

end ADM.Slice.GraphFlux
