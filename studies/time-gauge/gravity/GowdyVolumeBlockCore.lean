import GowdyVolumeBlockTest

/-! # Closing the transformed graph and identifying a differential expression

For a candidate graph it suffices to verify closedness, the formula on
finite-band packets and the weak identity obtained by moving the operator
onto these packets. No prior choice of a maximal operator domain is needed.
-/
noncomputable section
namespace ADM.Gowdy.VolumeBlock
open History Filter Set MeasureTheory
open VolumeFlow VolumeTrace VolumeCurrent
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Kin E ≃ₗᵢ[ℂ] H) {y z : H} {x w : Kin E}

theorem graph_approx (h : (y,z) ∈ (transported J).graph) :
    ∃ v w : ℕ → Kin E, (∀ n, v n ∈ core ∧ w n ∈ core ∧ TimesK (v n) (w n)) ∧
      Tendsto (fun n => J (v n)) atTop (𝓝 y) ∧ Tendsto (fun n => J (w n)) atTop (𝓝 z) := by
  obtain ⟨x,u,hx,rfl,rfl⟩ := (graph_exists J).mp h
  exact ⟨_,_,(VolumeOperator.core_approx hx).1,
    (J.continuous.tendsto x).comp (VolumeOperator.trim_tendsto x),
    (J.continuous.tendsto u).comp (VolumeOperator.trim_tendsto u)⟩

theorem graph_induction (D : H → H → Prop) (hc : IsClosed {p : H × H | D p.1 p.2})
    (hp : ∀ v w : Kin E, v ∈ core → TimesK v w → D (J v) (J w))
    (h : (y,z) ∈ (transported J).graph) : D y z := by
  obtain ⟨v,w,hw,hv',hw'⟩ := graph_approx J h
  exact hc.mem_of_tendsto (hv'.prodMk_nhds hw') (Eventually.of_forall fun n =>
    hp (v n) (w n) (hw n).1 (hw n).2.2)

/-- The weak identity gives maximality. Closedness and the packet formulas
give the opposite inclusion by simultaneous graph approximation. -/
theorem identify (D : H → H → Prop) (hc : IsClosed {p : H × H | D p.1 p.2})
    (hp : ∀ v w : Kin E, v ∈ core → TimesK v w → D (J v) (J w))
    (ht : ∀ y z : H, D y z → ∀ v w : Kin E, v ∈ core → TimesK v w →
      ⟪y,J w⟫_ℂ = ⟪z,J v⟫_ℂ) :
    (y,z) ∈ (transported J).graph ↔ D y z :=
  ⟨graph_induction J D hc hp,fun h => (test_iff J).mpr (ht y z h)⟩

theorem identify_band (D : H → H → Prop) (hc : IsClosed {p : H × H | D p.1 p.2})
    (hp : ∀ (p v w : Kin E) (R : ℝ), 0 ≤ R → TimesK p v → TimesK v w →
      Band R p → Band R v → D (J v) (J w))
    (ht : ∀ y z : H, D y z → ∀ (p v w : Kin E) (R : ℝ), 0 ≤ R → TimesK p v → TimesK v w →
      Band R p → Band R v → ⟪y,J w⟫_ℂ = ⟪z,J v⟫_ℂ) :
    (y,z) ∈ (transported J).graph ↔ D y z := by
  refine ⟨graph_induction J D hc ?_,fun h => (test_band_iff J).mpr (ht y z h)⟩
  rintro v w ⟨p,hv,R,hR,hb,ha⟩ hw
  exact hp p v w R hR hv hw ha hb

theorem unique (T : LinearPMap ℂ H H) (hc : T.IsClosed) (hs : T.IsFormalAdjoint T)
    (hp : ∀ v w : Kin E, v ∈ core → TimesK v w → (J v,J w) ∈ T.graph) :
    T = transported J := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨y,z⟩
  symm
  refine identify J (fun u v => (u,v) ∈ T.graph) hc hp ?_
  intro a b hab v w hv hw
  obtain ⟨x,hx,hb⟩ := T.mem_graph_iff.mp hab
  obtain ⟨u,hu,he⟩ := T.mem_graph_iff.mp (hp v w hv hw)
  change x.val = a at hx
  change T x = b at hb
  change u.val = J v at hu
  change T u = J w at he
  rw [← hx,← hb,← hu,← he]
  exact (hs x u).symm

variable [CompleteSpace H]

theorem graph_closure : (minimal J).graph.topologicalClosure = (transported J).graph := by
  apply le_antisymm
  · exact closure_minimal (LinearPMap.le_graph_of_le (minimal_le J)) (closed J)
  rintro ⟨y,z⟩ h
  obtain ⟨v,w,hw,hv',hw'⟩ := graph_approx J h
  exact mem_closure_of_tendsto (hv'.prodMk_nhds hw') (Eventually.of_forall fun n =>
    (mapped_minimal_iff J).mpr ⟨(hw n).1,(hw n).2.2⟩)

theorem minimal_closure : (minimal J).closure = transported J := by
  have h : (minimal J).IsClosable := ⟨transported J,graph_closure J⟩
  apply LinearPMap.eq_of_eq_graph
  exact h.graph_closure_eq_closure_graph.symm.trans (graph_closure J)

theorem hasCore : (transported J).HasCore (packets J) := by
  have h := LinearPMap.closureHasCore (minimal J)
  rw [minimal_domain,minimal_closure] at h
  exact h

#print axioms graph_approx
#print axioms graph_induction
#print axioms identify
#print axioms identify_band
#print axioms unique
#print axioms graph_closure
#print axioms minimal_closure
#print axioms hasCore

end ADM.Gowdy.VolumeBlock
