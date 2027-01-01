import SplitSemiRadius
import SplitSemiTail

/-! # A single schedule controls all fixed products on all polynomial basis inputs -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
open FiniteCut MvPolynomial
open SplitWick.Wave.Cube (Frequency)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
variable {d : ℕ → ℝ}

theorem fast (m : ℕ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+1)^m * tolerance j) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j =>
    mul_nonneg (by positivity) (tol_pos j).le) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [tolerance,←div_eq_mul_inv]
  have h : 0 < (j:ℝ)+1 := by positivity
  rw [div_le_div_iff₀ (by positivity) h,one_mul,←pow_succ]
  exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) j)]) (Nat.succ_le_succ hj)

theorem Small.fast (hd : Small d) (m : ℕ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+1)^m * d j) atTop (𝓝 0) := by
  refine squeeze_zero' (hd.mono fun j h => mul_nonneg (by positivity) h.1.le) ?_ (Semi.fast m)
  exact hd.mono fun j h => mul_le_mul_of_nonneg_left
    (h.2.trans (Classical.choose_spec (choose_radius j)).2.1) (by positivity)

theorem Small.zero (hd : Small d) : Tendsto d atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using hd.fast 0

abbrev Background := ∀ j, Config (W.index j) Slot

def Bounded (x : Background) : Prop :=
  ∀ᶠ j in atTop, ∀ a, |x j a| ≤ (j:ℝ)+1

variable {x : Background}

def residual (d : ℕ → ℝ) (x : Background) (w : History) (j : ℕ) :
    CellPoly →ₗ[ℂ] Finite.Space :=
  Finite.embed.comp (raw w (d j) (x j)) - (predicted w (x j):ℂ) • Finite.embed

theorem Small.basic_bound (hd : Small d) (hx : Bounded x) (w : History) (z : Occ) :
    ∃ m, ∀ᶠ j : ℕ in atTop, ‖residual d x w j (basic z)‖ ≤
      ((j:ℝ)+1)^(m:ℕ) * tolerance j := by
  obtain ⟨m,k,h⟩ := product_bound w
  refine ⟨m,?_⟩
  filter_upwards [hd.pass,hx,h,eventually_ge_atTop k,eventually_ge_atTop (code z)]
    with j pass b h' hk hz
  have hz' : z ∈ seed j :=
    mem_insert_of_mem (mem_preimage.mpr (mem_range_succ_iff.mpr hz))
  exact h' _ _ _ _ (tol_pos j) (fun t ht => pass z hz' t (ht.trans hk) _ b)

#print axioms fast
#print axioms Small.fast
#print axioms Small.zero
#print axioms Small.basic_bound

end ADM.Split.Semi
