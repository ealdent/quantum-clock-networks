import TorusBoundaryDichotomy

/-! # Finitely many binary experiments for all well-separated pairs -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open Filter Set
open AntiWick.Infinite.Ray (Approx)
open TorusTomography (Probe unit unit_norm)
open scoped InnerProductSpace ComplexConjugate
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open TorusRead (read read_continuous read_mem)
variable [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE
variable {D : Submodule ℂ E}
variable (A : TorusUnitary.Path E) (κ s : ℝ) {J : Set ℝ}

/-- Different pairs of candidate scales may use different members of this finite set. -/
theorem finite_menu (hD : Dense (D : Set E)) (hJ : IsCompact J)
    (d : ℝ) (ha : ∀ r ∈ J, ∀ t ∈ J, d ≤ t-r →
      ∀ z : ℂ, ‖z‖ = 1 → Approx (A.U κ r t) z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : Finset (Probe D), ∀ r ∈ J, ∀ t ∈ J, d ≤ t-r →
      ∃ w ∈ P, 1 - ε < read A κ s w.p w.x r ∧ read A κ s w.p w.x t < ε := by
  classical
  let K := J ×ˢ J ∩ {z : ℝ × ℝ | d ≤ z.2 - z.1}
  have hK : IsCompact K := (hJ.prod hJ).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hh (z : ↥K) := dichotomy A κ s z.val.1 z.val.2 hD
    (ha _ z.property.1.1 _ z.property.1.2 z.property.2) he
  choose w hw using hh
  let W (y : ℝ × ℝ) (hy : y ∈ K) : Set (ℝ × ℝ) :=
    {z | 1 - ε < read A κ s (w ⟨y,hy⟩).p (w ⟨y,hy⟩).x z.1 ∧
      read A κ s (w ⟨y,hy⟩).p (w ⟨y,hy⟩).x z.2 < ε}
  have hn (y : ℝ × ℝ) (hy : y ∈ K) : W y hy ∈ 𝓝 y := by
    have hc := read_continuous A κ s (w ⟨y,hy⟩).p (w ⟨y,hy⟩).x
    exact ((isOpen_lt continuous_const (hc.comp continuous_fst)).inter
      (isOpen_lt (hc.comp continuous_snd) continuous_const)).mem_nhds (hw ⟨y,hy⟩)
  obtain ⟨S,hS⟩ := hK.elim_nhds_subcover' W hn
  refine ⟨S.image w,?_⟩
  intro r hr t ht h
  obtain ⟨v,hv,hv'⟩ := mem_iUnion₂.mp (hS (show (r,t) ∈ K from ⟨⟨hr,ht⟩,h⟩))
  exact ⟨w v,Finset.mem_image_of_mem _ hv,hv'⟩

#print axioms finite_menu

end ADM.Quantum.TorusAtlas.Clip.Boundary
