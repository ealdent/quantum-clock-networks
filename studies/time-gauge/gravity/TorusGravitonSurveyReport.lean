import TorusGravitonSurveyFit
import TorusGravitonEdgeGeometry

/-! # The exact parameter ambiguity and compact report stability -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Set
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

/-- The elapsed scale difference, the same difference weighted by the launch
offset, and the time-weighted expansion signal. -/
def code (p : Edge.Parameters) : Edge.Parameters :=
  (Edge.elapsed p, Edge.elapsed p * p.2.1, Decode.W (Edge.elapsed p, p.1⁻¹))

theorem code_continuous {K : Set Edge.Parameters} (hk : ∀ p ∈ K, p.1 ≠ 0) :
    ContinuousOn code K := by
  have he : ContinuousOn Edge.elapsed K :=
    (continuous_snd.snd.sub continuous_snd.fst).continuousOn
  have hi : ContinuousOn (fun p => p.1⁻¹) K := continuous_fst.continuousOn.inv₀ hk
  exact he.prodMk ((he.mul continuous_snd.fst.continuousOn).prodMk
    (Decode.ideal_cont.snd.comp_continuousOn (he.prodMk hi)))

/-- The entire zero-duration diagonal has one code. Every other code has
a unique preimage. This identity also holds for the totalized inverse at zero. -/
theorem code_iff {p q : Edge.Parameters} :
    code p = code q ↔ p = q ∨ (p.2.1 = p.2.2 ∧ q.2.1 = q.2.2) := by
  constructor
  · intro h
    have he : Edge.elapsed p = Edge.elapsed q := congrArg Prod.fst h
    have hm : Edge.elapsed p * p.2.1 = Edge.elapsed q * q.2.1 :=
      congrArg (fun y : Edge.Parameters => y.2.1) h
    have hw : Decode.W (Edge.elapsed p, p.1⁻¹) = Decode.W (Edge.elapsed q, q.1⁻¹) :=
      congrArg (fun y : Edge.Parameters => y.2.2) h
    have hd : Decode.ideal (Edge.elapsed p, p.1⁻¹) = Decode.ideal (Edge.elapsed q, q.1⁻¹) :=
      Prod.ext (congrArg Sample.signal he) hw
    by_cases ht : Edge.elapsed p = 0
    · exact Or.inr ⟨(sub_eq_zero.mp ht).symm,(sub_eq_zero.mp (he.symm.trans ht)).symm⟩
    have hi := (Decode.ideal_eq_iff.mp hd).resolve_right fun h₀ => ht h₀.1
    have ha : p.1 = q.1 := inv_inj.mp (congrArg Prod.snd hi)
    rw [← he] at hm
    have hb := mul_left_cancel₀ ht hm
    refine Or.inl (Prod.ext ha (Prod.ext hb ?_))
    unfold Edge.elapsed at he
    rw [← hb] at he
    exact sub_left_inj.mp he
  · rintro (rfl | ⟨hp,hq⟩)
    · rfl
    simp [code,Edge.elapsed,Decode.W,hp,hq]

/-- The reported estimate can range over all of K even when the truth is
restricted to a smaller compact set P. No nonemptiness assumption is needed. -/
theorem report_radius {K P : Set Edge.Parameters} (hK : IsCompact K)
    (hk : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    {L : Edge.Parameters × Edge.Parameters → ℝ} (hc : ContinuousOn L (K ×ˢ P))
    (hz : ∀ q ∈ K, ∀ p ∈ P, code q = code p → L (q,p) = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∀ p ∈ P, dist (code q) (code p) < δ → L (q,p) < ε := by
  have h := code_continuous hk
  have hd : ContinuousOn (fun x => dist (code x.1) (code x.2)) (K ×ˢ P) :=
    (continuous_fst.dist continuous_snd).comp_continuousOn (h.prodMap (h.mono hsub))
  obtain ⟨δ,hδ,hm⟩ := compact_modulus (hK.prod hP) hd hc (fun _ _ => dist_nonneg)
    (fun x hx heq => hz x.1 hx.1 x.2 hx.2 (dist_eq_zero.mp heq)) (ε/2) (half_pos he)
  exact ⟨δ,hδ,fun q hq p hp heq =>
    ((le_abs_self _).trans (hm (q,p) ⟨hq,hp⟩ heq)).trans_lt (half_lt_self he)⟩

#print axioms code_continuous
#print axioms code_iff
#print axioms report_radius

end ADM.Quantum.Osgood.Pair.Survey
