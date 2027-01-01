import ShiftOrder

/-! # The weak spatial commutator in any Hilbert realization -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
open Weight.OrderTest
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

variable {G : L → Prop} {A : L} (q : Observes G A) (ℓ : domain G →ₗ[ℂ] ℂ)

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : domain G →ₗ[ℂ] H)

/-- Only the matrix elements between the cyclic vector and the chosen probes enter.
The vector d need not be given by a common operator on the rest of the domain. -/
def Weak (r : ℝ) := ∀ h : R, ∃ d : H, ∀ n f, Harmonic n f →
  ⟪d,J (readout q f)⟫_ℂ - ⟪J (readout q f),d⟫_ℂ =
    -Complex.I * ℓ (readout q (test r f h))

theorem finite_cost {r : ℝ} (hj : Realizes ℓ J) (h : Weak q ℓ J r) :
    FiniteCost q ℓ r := by
  intro u
  obtain ⟨d,hd⟩ := h u
  refine ⟨(2*‖d‖)^2,sq_nonneg _,?_⟩
  intro n f hf
  have b := norm_sub_le ⟪d,J (readout q f)⟫_ℂ ⟪J (readout q f),d⟫_ℂ
  rw [hd n f hf,norm_mul,norm_neg,Complex.norm_I,one_mul] at b
  rw [mean_apply,moment,hj,Complex.ofReal_re,← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*‖d‖ * ‖J (readout q f)‖)]
  refine (Complex.abs_re_le_norm _).trans (b.trans ?_)
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  exact le_of_eq (by ring)

theorem weak_zero {r : ℝ} (hp : DensityPositive A) (ho : OrderPositive ℓ)
    (hr : r ≠ 0) (hj : Realizes ℓ J) (h : Weak q ℓ J r) : ℓ (readout q 1) = 0 :=
  cost_vanish q ℓ hp ho hr (finite_cost q ℓ J hj h)

variable (hG : ∀ {a}, Low a → G a)

theorem weak_null (ho : OrderPositive ℓ) (hj : Realizes ℓ J)
    (h : Weak (inverse_observed hG) ℓ J 1) {a : L} (ha : Low a) (p : domain G) :
    J (Weight.insert (hG ha) p) = 0 :=
  InverseNull.realized_zero ho hG (inverse_zero ℓ hG ho (finite_cost _ ℓ J hj h)) hj ha p

def Gram : Prop :=
  ∀ a b, ⟪J a,J b⟫_ℂ = ℓ (times (adj a) b)

theorem Gram.realizes (g : Gram ℓ J) : Realizes ℓ J := by
  intro p
  rw [square,← g,inner_self_eq_norm_sq_to_K]
  simp only [Complex.ofReal_pow,Complex.coe_algebraMap]

def Corrected : Prop := ∀ h : R, ∃ T : Module.End ℂ (domain G), ∃ b : domain G,
  (∀ p, (T p).val = D (Positivity.axisShift 0 h) p.val + (times b p).val) ∧
  (∀ p v, ⟪J (T p),J v⟫_ℂ = ⟪J p,J (T v)⟫_ℂ)

theorem corrected_weak {r : ℝ} (hA : DensityFactor A r)
    (g : Gram ℓ J) (hc : Corrected J) : Weak q ℓ J r := by
  intro h
  obtain ⟨T,b,ht,hs⟩ := hc h
  have h1 : T (unit G) = b := by
    apply Subtype.ext
    rw [ht]
    change D _ seed + _ = _
    rw [D_seed,zero_add]
    apply Subtype.ext
    funext z
    rw [times_val,unit_val,mul_one]
  refine ⟨J b,fun n f _ => ?_⟩
  have e : T (readout q f) = (-Complex.I) • readout q (test r f h) + times b (readout q f) := by
    apply Subtype.ext
    rw [ht,Submodule.coe_add,Submodule.coe_smul_of_tower]
    exact congrArg (· + (times b (readout q f)).val) (hit_formula hA f h)
  have a := hs (unit G) (readout q f)
  rw [h1,e,map_add,map_smul,inner_add_right,inner_smul_right,
    g (unit G),unit_left,g (unit G),unit_left] at a
  rw [a,g (readout q f)]
  have times_eq : times (adj (readout q f)) b = times b (readout q f) := by
    change times (adj (label (q.window f))) b = times b (label (q.window f))
    rw [adj_label]
    apply OrderTest.ext
    intro z
    rw [times_val,times_val,mul_comm]
  rw [times_eq,add_sub_cancel_right]

#print axioms finite_cost
#print axioms weak_zero
#print axioms weak_null
#print axioms Gram.realizes
#print axioms corrected_weak
end ADM.Quantum.ShiftBound
