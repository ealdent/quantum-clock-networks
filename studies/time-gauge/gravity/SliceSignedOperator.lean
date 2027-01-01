import SliceSignedOperatorSign

/-! # Signed rigidity is equivalent to the scalar support condition -/
noncomputable section
namespace ADM.Slice.Signed
open Pair ContinuousMeter Filter Set
open Endpoint (q halfSq Mean readAlgebra mem_readAlgebra asMean)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E) (S : Set C(Ω,ℝ)) (p : Band Ω)

namespace Band

omit [CompactSpace Ω] in
theorem rows_mul {p : Band Ω} {t : ℝ} {X Y Z : C(Ω,ℝ)}
    (h : p.Rows t X Y Z) (hq : ∀ ξ, 0 < q (p.a ξ) (p.b ξ) t) : X * Y = Z := by
  have he := Endpoint.Band.rows_mul (p.positive_rows h) hq
  rw [mul_mul_mul_comm,p.orientation_sq,one_mul] at he
  exact he

theorem law_of_sharp (hr : p.r ∈ D.sharp) (ha : p.a ∈ D.sharp) (hb : p.b ∈ D.sharp) :
    p.Law D.avg := by
  filter_upwards [p.row_exists,p.positive_near] with t ht hp
  obtain ⟨X,Y,Z,hX⟩ := ht
  have hs : X ∈ D.sharp := by
    apply D.sharp_iff_indistinguishable.mpr
    intro ξ η he
    rw [hX.1,hX.1,he _ hr,he _ ha,he _ hb]
  exact ⟨X,Y,Z,hX,((D.mem_sharp.mp hs Y).symm.trans (congrArg D.avg (rows_mul hX hp)))⟩

theorem sharp_of_law
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) (hp : p.PureOn D S) :
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp :=
  p.sharp_of_orientation D S hc hs hl
    (p.orientation_sharp D (p.sharp_moments D S hc hs hl hp).1)

theorem law_iff
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hp : p.PureOn D S) :
    p.Law D.avg ↔ p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp :=
  ⟨fun hl => p.sharp_of_law D S hc hs hl hp, fun h => p.law_of_sharp D h.1 h.2.1 h.2.2⟩

/-- On the operator law, sharp orientation is both necessary and sufficient. -/
theorem orientation_iff
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    p.orientation ∈ D.sharp ↔ p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp := by
  refine ⟨p.sharp_of_orientation D S hc hs hl,?_⟩
  rintro ⟨hr,ha,hb⟩
  apply p.orientation_sharp D
  apply D.sharp_iff_indistinguishable.mpr
  intro ξ η he
  change p.r ξ * halfSq (p.a ξ) (p.b ξ) = p.r η * halfSq (p.a η) (p.b η)
  rw [he _ hr,he _ ha,he _ hb]

private theorem constant_of_square {m : Mean Ω} {f : C(Ω,ℝ)}
    (hm : m.avg (f*f) = m.avg f * m.avg f) {ξ : Ω} (hξ : ξ ∈ m.support) :
    f ξ = m.avg f := by
  let u := f - m.avg f • (1 : C(Ω,ℝ))
  have h : m.avg (u*u) = 0 := by
    simp only [u,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,map_sub,
      map_smul,m.one,hm,smul_eq_mul]
    ring
  have hz := m.on_support (f:=u*u) (fun η => mul_self_nonneg (u η)) h hξ
  have hu : u ξ = 0 := mul_self_eq_zero.mp hz
  simpa [u,sub_eq_zero] using hu

/-- The scalar support hypothesis is itself necessary. The measured values of
r, rs and r²s times the midpoint recover all three parameters on the support. -/
theorem pure_of_sharp (hs : p.NormalReadings S)
    (hr : p.r ∈ D.sharp) (ha : p.a ∈ D.sharp) (hb : p.b ∈ D.sharp) :
    p.PureOn D S := by
  intro φ h1 hp hm hl ξ hξ η hη
  have he (f : C(Ω,ℝ)) (hf : f ∈ D.sharp) (hu : D.avg f ∈ readAlgebra D S) :
      f ξ = f η := by
    let m := asMean D h1 hp
    have h : m.avg (f*f) = m.avg f * m.avg f := by
      change φ (D.avg (f*f)) = φ (D.avg f) * φ (D.avg f)
      rw [D.mem_sharp_iff.mp hf,(hm _ hu _).1]
    exact (constant_of_square h hξ).trans (constant_of_square h hη).symm
  have hr0 : p.r ∈ S := by
    have hh := ((p.normalReadings_iff S).mp hs).self_of_nhds
    have heq : p.root 0 = p.r := by ext; simp [root,q]
    rwa [heq] at hh
  have hmid : p.mid ∈ D.sharp := by
    apply D.sharp_iff_indistinguishable.mpr
    intro i j h
    change (p.a i + p.b i)/2 = (p.a j + p.b j)/2
    rw [h _ ha,h _ hb]
  have hsq : p.widthSq ∈ D.sharp := by
    apply D.sharp_iff_indistinguishable.mpr
    intro i j h
    change halfSq (p.a i) (p.b i) = halfSq (p.a j) (p.b j)
    rw [h _ ha,h _ hb]
  obtain ⟨hB,hU,hV,_⟩ := p.read_moments D S hs hl
  have hw : p.weight ∈ D.sharp := D.sharp.mul_mem (D.sharp.mul_mem hr hr) hsq
  have hr' := he _ hr (mem_readAlgebra D S hr0)
  have hB' := he p.signedWidth (D.sharp.mul_mem hr hsq) hB
  have hU' := he p.weight hw hU
  have hV' := he _ (D.sharp.mul_mem hw hmid) hV
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,hU'] at hV'
  rw [signedWidth,ContinuousMap.mul_apply,ContinuousMap.mul_apply,hr'] at hB'
  exact ⟨hr',mul_left_cancel₀ (p.weight_pos η).ne' hV',mul_left_cancel₀ (p.ne η) hB'⟩

/-- No scalar theorem is assumed in this equivalence. -/
theorem law_pure_iff
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) :
    p.Law D.avg ∧ p.PureOn D S ↔ p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp := by
  constructor
  · exact fun h => p.sharp_of_law D S hc hs h.1 h.2
  · rintro ⟨hr,ha,hb⟩
    exact ⟨p.law_of_sharp D hr ha hb,p.pure_of_sharp D S hs hr ha hb⟩

/-- Under the local operator law, the remaining obstruction is precisely
whether each allowed scalarization sees only one orientation. -/
theorem orientation_iff_pureOn
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    p.orientation ∈ D.sharp ↔ p.PureOn D S :=
  (p.orientation_iff D S hc hs hl).trans
    ((p.law_pure_iff D S hc hs).symm.trans (and_iff_right hl))

#print axioms orientation_iff_pureOn
#print axioms rows_mul
#print axioms law_of_sharp
#print axioms sharp_of_law
#print axioms law_iff
#print axioms orientation_iff
#print axioms pure_of_sharp
#print axioms law_pure_iff

end Band
end ADM.Slice.Signed
