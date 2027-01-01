import TorusOsgoodCauchy
import TorusAntiWickSupport

/-! # Low/high commutator bound from the two level identities

F and G stand for the two Toeplitz operators. W is the quantization
of the ordinary product. B is the ordered first derivative contraction,
including its factor of ℏ. The core is only required to be dense. -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h t δ ε : ℝ}

variable {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {p : Bands ι} {u w : ι → E → H} {high : Bool} {b d : ℝ}
  {F G W B R P : E →L[ℂ] E}

def Levels (p : Bands ι) (u w : ι → E → H) (F G W B : E →L[ℂ] E) : Prop :=
  ∃ s : Set E, Dense s ∧ ∀ x ∈ s, ∀ y ∈ s,
    HasSum (weighted p.outside u w x y) ⟪x,(W - F*G) y⟫_ℂ ∧
    HasSum (weighted (counted p) u w x y) ⟪x,B y⟫_ℂ

theorem dense_bound {s : Set E} (hs : Dense s) (A : E →L[ℂ] E) (hb : 0 ≤ b)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖⟪x,A y⟫_ℂ‖ ≤ ‖x‖ * (b*‖y‖)) :
    ‖A‖ ≤ b := by
  let S := {z : E × E | ‖⟪z.1,A z.2⟫_ℂ‖ ≤ ‖z.1‖ * (b*‖z.2‖)}
  have hc : IsClosed S := isClosed_le
    (continuous_fst.inner (𝕜:=ℂ) (A.continuous.comp continuous_snd)).norm
    (continuous_fst.norm.mul (continuous_const.mul continuous_snd.norm))
  have hsub : s ×ˢ s ⊆ S := fun z hz => h z.1 hz.1 z.2 hz.2
  exact AntiWick.norm_of_inner_bound A hb fun x y =>
    closure_minimal hsub hc ((hs.prod hs) (x,y))

theorem product_bound (hh : 0 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : Budget p high h b u) (hw : Budget p high h d w)
    (hc : Cancel p high u w) (he : Levels p u w F G W B) :
    ‖B - (W-F*G)‖ ≤ h*b*d := by
  obtain ⟨s,hs,hxy⟩ := he
  apply dense_bound hs _ (by positivity)
  intro x hx y hy
  obtain ⟨h1,h2⟩ := hxy x hx y hy
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  have r : Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, (weighted (counted p) u w x y i - weighted p.outside u w x y i))
      atTop (𝓝 (⟪x,B y⟫_ℂ - ⟪x,(W-F*G) y⟫_ℂ)) := h2.sub h1
  exact le_of_tendsto r.norm (Eventually.of_forall (partial_error hh hb hd hu hw hc x y))

/-- Here P quantizes the Poisson bracket of the second symbol with the
first. With Z = (Q − iP)/√2, the difference of ordered first contractions
is iℏ times this P. -/
theorem bracket_identity (hh : 0 < h) (ha : B-R = (Complex.I*(h:ℂ)) • P)
    (W : E →L[ℂ] E) :
    bracket h F G - P =
      (Complex.I/(h:ℂ)) • ((B - (W-F*G)) - (R - (W-G*F))) := by
  have eq : (B - (W-F*G)) - (R - (W-G*F)) = (F*G-G*F) + (B-R) := by abel
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hq : Complex.I/(h:ℂ) * (Complex.I*(h:ℂ)) = -1 := by
    field_simp
    simp
  rw [eq,ha,smul_add,smul_smul,hq,neg_one_smul,bracket,sub_eq_add_neg]

theorem commutator_bound (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : Budget p high h b u) (hw : Budget p high h d w)
    (hc : Cancel p high u w) (h1 : Levels p u w F G W B) (h2 : Levels p w u G F W R)
    (ha : B-R = (Complex.I*(h:ℂ)) • P) :
    ‖bracket h F G - P‖ ≤ 2*b*d := by
  rw [bracket_identity hh ha W,norm_smul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (product_bound hh.le hb hd hu hw hc h1)
    (product_bound hh.le hd hb hw hu hc.symm h2))) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

#print axioms dense_bound
#print axioms product_bound
#print axioms bracket_identity
#print axioms commutator_bound
end ADM.Quantum.Osgood
