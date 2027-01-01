import SplitSemiTest

/-! # Joint semiclassical convergence for moving lattice configurations -/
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

variable {n : ℕ} {κ τ : Type} {l : Filter τ}

theorem Smooth.continuous {p : Config n κ → ℝ} (hp : Smooth p) : Continuous p := by
  have h (s : List (Addr n κ)) : Continuous (fun x : Config n κ => mono x s) := by
    induction s with
    | nil => exact continuous_const
    | cons a r ih =>
      simp only [mono_cons]
      exact (continuous_apply a).mul ih
  obtain ⟨P, rfl⟩ := hp
  unfold Block.eval
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (h (P.w i))

namespace Test

variable {d : τ → ℝ} {x : τ → Config n Slot} {q : Config n Slot}

/-- The commutator rule is exact for arbitrary displacements, including moving ones. -/
theorem moving_rule (x : τ → Config n Slot) (hd : ∀ i, d i ≠ 0) :
    Rule (fun i => d i ^ 2) (fun i => displaced (Fock n) (x i) (d i)) := by
  intro a b
  funext i
  exact congrFun (displaced_rule (W.quantum_law n Slot) (x i) hd a b) i

theorem regular (t : Test n) (x : τ → Config n Slot)
    (hd : Tendsto d l (𝓝 0)) (hn : ∀ i, d i ≠ 0) :
    Regular l (fun i => displaced (Fock n) (x i) (d i)) t.symbol
      (fun i => t.value (d i) (x i)) := by
  induction t with
  | word s =>
    have hc (a b : Addr n Slot) :
        Tendsto (fun i => (displaced (Fock n) (x i) (d i)).C a b) l (𝓝 0) :=
      displaced_limit (Fock n) 0 hd a b
    exact regular_word hc s
  | pair _ _ hu hv => exact hu.bracket hv (moving_rule x hn)
  | mul _ _ hu hv => exact hu.mul hv

/-- The symbol in the error follows the varying configuration. -/
theorem error_limit (t : Test n) (v : CellPoly) (hd : Tendsto d l (𝓝[>] (0 : ℝ)))
    (hx : Tendsto x l (𝓝 q)) :
    Tendsto (fun i => t.error (d i) (x i) v) l (𝓝 0) := by
  let u (i : τ) := if d i = 0 then 1 else d i
  have hn (i : τ) : u i ≠ 0 := by by_cases hi : d i = 0 <;> simp [u,hi]
  have he : d =ᶠ[l] u := by
    filter_upwards [hd.eventually self_mem_nhdsWithin] with i hi
    exact (if_neg (ne_of_gt hi)).symm
  have hu : Tendsto u l (𝓝 0) := (hd.mono_right nhdsWithin_le_nhds).congr' he
  have h := (t.regular x hu hn).eval_embed (G := (Fock n).φ)
    (fun i a => displaced_φ _ _ _ _) hx hu v
  have hs : Tendsto (fun i => (t.symbol (x i) : ℂ)) l (𝓝 (t.symbol q : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((t.smooth.continuous.tendsto _).comp hx)
  have h₀ := (h.sub (hs.smul (tendsto_const_nhds (x := Finite.embed v)))).norm
  rw [sub_self,norm_zero] at h₀
  refine h₀.congr' ?_
  filter_upwards [he] with i hi
  rw [error,hi]

end Test

#print axioms Smooth.continuous
#print axioms Test.moving_rule
#print axioms Test.regular
#print axioms Test.error_limit

end ADM.Split.Semi
