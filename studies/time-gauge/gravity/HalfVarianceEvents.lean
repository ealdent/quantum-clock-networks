import HalfVarianceHilbert

/-! # The spectral events of the residual variance
Multiplication by indicator functions gives a normalized orthogonal
projection family. Its first moment is the descended variance.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 230000

variable {s r : Set Band}

private theorem bound_indicator (s : Set Band) :
    ∀ᵐ t ∂μ, ‖s.indicator (fun _ => (1:ℂ)) t‖ ≤ 1 :=
  Eventually.of_forall fun t => by by_cases ht : t ∈ s <;> simp [ht]

def event (hs : MeasurableSet s) : Physical →L[ℂ] Physical :=
  Chern.Hilbert.multiply μ _ (measurable_const.indicator hs) (bound_indicator s)

theorem event_ae (hs : MeasurableSet s) (x : Physical) :
    ⇑(event hs x) =ᵐ[μ] s.indicator ⇑x := by
  refine (Chern.Hilbert.multiply_ae μ _ (measurable_const.indicator hs)
    (bound_indicator s) x).trans (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s <;> simp [ht]

theorem event_univ (x : Physical) : event MeasurableSet.univ x = x := by
  apply Lp.ext
  simpa only [Set.indicator_univ] using event_ae MeasurableSet.univ x

theorem event_inter (hs : MeasurableSet s) (hr : MeasurableSet r) (x : Physical) :
    event hs (event hr x) = event (hs.inter hr) x := by
  apply Lp.ext
  filter_upwards [event_ae hs (event hr x),event_ae hr x,event_ae (hs.inter hr) x]
    with t he hi hk
  by_cases h : t ∈ s <;> by_cases k : t ∈ r <;> simp [he,hi,hk,h,k]

theorem event_idem (hs : MeasurableSet s) (x : Physical) : event hs (event hs x) = event hs x := by
  simpa only [inter_self] using event_inter hs hs x

theorem event_selfAdjoint (hs : MeasurableSet s) : IsSelfAdjoint (event hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae hs x,event_ae hs y] with t he hi
  by_cases h : t ∈ s <;> simp [he,hi,h]

theorem event_V (hs : MeasurableSet s) (x : Physical) : event hs (V x) = V (event hs x) := by
  apply Lp.ext
  filter_upwards [event_ae hs (V x),V_ae x,V_ae (event hs x),event_ae hs x]
    with t he hi hk hl
  by_cases h : t ∈ s <;> simp [he,hi,hk,hl,h]

theorem event_inner (hs : MeasurableSet s) (x y : Physical) :
    ⟪x,event hs y⟫_ℂ = ∫ t in s, ⟪x t,y t⟫_ℂ ∂μ := by
  rw [L2.inner_def,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [event_ae hs y] with t he
  by_cases h : t ∈ s <;> simp [he,h]

theorem event_countable (a : ℕ → Set Band) (ha : ∀ i, MeasurableSet (a i))
    (hd : Pairwise (Function.onFun Disjoint a)) (x y : Physical) :
    HasSum (fun i => ⟪x,event (ha i) y⟫_ℂ)
      ⟪x,event (MeasurableSet.iUnion ha) y⟫_ℂ := by
  simp_rw [event_inner]
  exact hasSum_integral_iUnion ha hd (L2.integrable_inner (𝕜:=ℂ) x y).integrableOn

theorem first_moment (x y : Physical) :
    ⟪x,V y⟫_ℂ = ∫ t : Band, (t.val:ℂ)*⟪x t,y t⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [V_ae y] with t ht
  rw [ht,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]

theorem event_vacuum (hs : MeasurableSet s) :
    ‖event hs (rig 1)‖^2 = (μ s).toReal := by
  have hm : ⟪event hs (rig 1),event hs (rig 1)⟫_ℂ =
      ⟪rig 1,event hs (event hs (rig 1))⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (event_selfAdjoint hs)) _ _
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),hm]
  have e : ⟪rig 1,event hs (rig 1)⟫_ℂ = ((μ s).toReal:ℂ) := by
    rw [event_inner]
    calc
      _ = ∫ _t in s, (1:ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae rig_one_ae] with t ht
        rw [ht,RCLike.inner_apply,map_one,mul_one]
      _ = _ := by rw [setIntegral_const,Complex.real_smul, mul_one]; rfl
  change RCLike.re ⟪rig 1,event hs (event hs (rig 1))⟫_ℂ = _
  rw [event_idem,e]
  rfl

def below (b : ℝ) : Set Band := {t | t.val ≤ b}
theorem below_measurable (b : ℝ) : MeasurableSet (below b) :=
  measurableSet_le measurable_subtype_coe measurable_const

theorem below_probability (b : ℝ) (hb : b ∈ Band) :
    ‖event (below_measurable b) (rig 1)‖^2 = b := by
  have him : Subtype.val '' below b = Icc (0:ℝ) b := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.property.1,ht⟩
    · intro h
      exact ⟨⟨x,h.1,h.2.trans hb.2⟩,h.2,rfl⟩
  rw [event_vacuum,μ,Chern.Hilbert.interval,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,him,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hb.1]

#print axioms event_inter
#print axioms event_selfAdjoint
#print axioms event_V
#print axioms event_countable
#print axioms first_moment
#print axioms event_vacuum
#print axioms below_probability
end ADM.Quantum.HalfFock.Variance
