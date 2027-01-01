import SliceCouplingSymbol
import SliceCouplingMatches

/-! # Coupling constraint from the unit lapse and one arbitrary lapse -/
noncomputable section
namespace ADM.Slice.Coupling
open Module Symbol
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000
open Pair

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ (Ω → E)} {p : Ω → ℂ} {hp : Stable D p}
    {K L A B : End ℂ D} {a b n : Ω → Op E}
    {h : ℝ} {x : X} {M : X → ℝ}

/-- Cancel the common factor −iℏ. Only at the chosen fiber do the
coefficients need to be bounded operators. -/
theorem normal_mixed {a b n : Op E} (hh : h ≠ 0)
    (he : br (coefficient h 1 x n.toLinearMap) b.toLinearMap +
      br a.toLinearMap (coefficient h M x n.toLinearMap) = 0) :
    Matches a b (M x) n := by
  have hl : br (coefficient h 1 x n.toLinearMap) b.toLinearMap =
      (-Complex.I * (h:ℂ)) • (-br b.toLinearMap n.toLinearMap) := by
    rw [coefficient,Pi.one_apply,Complex.ofReal_one,mul_one,br,br,
      smul_mul_assoc,mul_smul_comm,neg_sub,smul_sub]
  have hr : br a.toLinearMap (coefficient h M x n.toLinearMap) =
      (-Complex.I * (h:ℂ)) • ((M x:ℂ) • br a.toLinearMap n.toLinearMap) := by
    rw [coefficient,br,br,mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub]
  rw [hl,hr,← smul_add] at he
  have hne := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh)
  have eq := neg_add_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hne)
  unfold Matches
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  ext v
  exact DFunLike.congr_fun eq v

theorem normal (hh : h ≠ 0)
    (hK : Leibniz K hp (fun o => coefficient h 1 x (n o).toLinearMap))
    (hL : Leibniz L hp (fun o => coefficient h M x (n o).toLinearMap))
    (ha : Acts A (fun o => (a o).toLinearMap))
    (hb : Acts B (fun o => (b o).toLinearMap))
    (he : br (br (K+A) (L+B) - br K L) (mult hp) = 0)
    (o : Ω) (hs : Function.Surjective (evaluation D o)) :
    Matches (a o) (b o) (M x) (n o) :=
  normal_mixed hh (mixed hK hL ha hb he o hs)

/-- A zero-order shift to the RHS is allowed even if it differs
between the two representations. -/
theorem normal_of_acts {C : Ω → End ℂ E} (hh : h ≠ 0)
    (hK : Leibniz K hp (fun o => coefficient h 1 x (n o).toLinearMap))
    (hL : Leibniz L hp (fun o => coefficient h M x (n o).toLinearMap))
    (ha : Acts A (fun o => (a o).toLinearMap))
    (hb : Acts B (fun o => (b o).toLinearMap))
    (he : Acts (br (K+A) (L+B) - br K L) C)
    (o : Ω) (hs : Function.Surjective (evaluation D o)) :
    Matches (a o) (b o) (M x) (n o) :=
  normal hh hK hL ha hb (he.commutes hp) o hs

theorem normal_test {o : Ω} (hh : h ≠ 0)
    (hK : Leibniz K hp (fun o => coefficient h 1 x (n o).toLinearMap))
    (hL : Leibniz L hp (fun o => coefficient h M x (n o).toLinearMap))
    (ha : Acts A (fun o => (a o).toLinearMap))
    (hb : Acts B (fun o => (b o).toLinearMap))
    (hz : Centered (evaluation D o) (mult hp))
    (hc : ∀ v : E, (fun _ : Ω => v) ∈ D)
    (ht : ∀ v, (br (K+A) (L+B) (mult hp ⟨_,hc v⟩)).val o =
                 (br K L (mult hp ⟨_,hc v⟩)).val o) :
    Matches (a o) (b o) (M x) (n o) :=
  normal_mixed hh (mixed_test hK hL ha hb hz hc ht)

#print axioms normal_mixed
#print axioms normal
#print axioms normal_of_acts
#print axioms normal_test
end ADM.Slice.Coupling
