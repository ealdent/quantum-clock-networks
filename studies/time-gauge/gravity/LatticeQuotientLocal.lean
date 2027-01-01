import LatticeQuotientSegment

/-! Compactness permits passage from an arbitrary neighborhood to one
that contains every nearest translate for all sufficiently nearby times. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

/-- Translation equivalence of complete chart data, including the clock coordinate. -/
def SameOrbit (x y : Input S) : Prop := ∃ a : Point, x = action a y

theorem SameOrbit.refl (x : Input S) : SameOrbit x x := ⟨0,(action_at_zero _).symm⟩

theorem SameOrbit.symm {x y : Input S} (h : SameOrbit x y) : SameOrbit y x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨-a,by rw [action_comp,neg_add_cancel,action_at_zero]⟩

theorem SameOrbit.trans {x y z : Input S} (h : SameOrbit x y) (k : SameOrbit y z) :
    SameOrbit x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a+b,action_comp _ _ _⟩

variable {γ η : ℝ → Input S} {p : ℝ}

private theorem compact_angles {P : ℝ → Input S → Prop}
    (h : ∀ a : Point, ∀ᶠ z : ℝ × Point in 𝓝 (p,a), P z.1 (act z.2 (η z.1))) :
    ∀ᶠ t in 𝓝 p, ∀ a, P t (act a (η t)) := by
  let A : Set (ℝ × Point) := {z | P z.1 (act z.2 (η z.1))}
  have hs : ({p} : Set ℝ) ×ˢ angleBox ⊆ interior A := by
    rintro ⟨t,a⟩ ⟨ht,_⟩
    change t = p at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h a)
  obtain ⟨U,V,ho,_,hp,hv,hu⟩ := generalized_tube_lemma isCompact_singleton
    angleBox_compact isOpen_interior hs
  filter_upwards [ho.mem_nhds (hp (mem_singleton p))] with t ht a
  obtain ⟨b,hb,he⟩ := angleBox_rep (S:=S) a
  rw [← he]
  change (t,b) ∈ A
  exact interior_subset (hu (show (t,b) ∈ U ×ˢ V from ⟨ht,hv hb⟩))

private theorem joint (hγ : ContinuousAt γ p) (hη : ContinuousAt η p) (a : Point) :
    ContinuousAt (fun z : ℝ × Point => γ z.1) (p,a) ∧
    ContinuousAt (fun z : ℝ × Point => act z.2 (η z.1)) (p,a) := by
  have h₁ := hγ.comp (f:=Prod.fst) (x:=(p,a)) continuousAt_fst
  have h₂ := hη.comp (f:=Prod.fst) (x:=(p,a)) continuousAt_fst
  have h₃ := (act_continuous (S:=S)).continuousAt.comp (continuousAt_snd.prodMk h₂)
  simp only [Function.comp_def] at h₁ h₃
  exact ⟨h₁,h₃⟩

theorem eventually_separate (hγ : ContinuousAt γ p) (hη : ContinuousAt η p)
    (hn : ¬ SameOrbit (γ p) (η p)) : ∀ᶠ t in 𝓝 p, ¬ SameOrbit (γ t) (η t) := by
  have ht : ∀ᶠ t in 𝓝 p, ∀ a, γ t ≠ act a (η t) := by
    apply compact_angles (P:=fun t y => γ t ≠ y)
    intro a
    obtain ⟨hf,hg⟩ := joint hγ hη a
    exact ((hf.sub hg).eventually_ne (sub_ne_zero.mpr
      (show γ p ≠ act a (η p) from fun h => hn ⟨a,h⟩))).mono
        (fun _ h => sub_ne_zero.mp h)
  exact ht.mono fun _ h ⟨a,ha⟩ => h a ha

theorem nearest_eventually (hγ : ContinuousAt γ p) (hη : ContinuousAt η p)
    (hm : SameOrbit (γ p) (η p)) {W : Set (Input S)} (hW : W ∈ 𝓝 (γ p)) :
    ∀ᶠ t in 𝓝 p, ∀ a, Nearest (γ t) (η t) a → act a (η t) ∈ W := by
  obtain ⟨b,hb⟩ := hm
  let P (t : ℝ) (y : Input S) :=
    euclidean S (γ t-y) (γ t-y) ≤ squareGap (γ t) (η t) b → y ∈ W
  suffices h : ∀ᶠ t in 𝓝 p, ∀ a, P t (act a (η t)) from
    h.mono fun _ ht a ha => ht a (ha b)
  apply compact_angles
  intro a
  obtain ⟨_,hg⟩ := joint hγ hη a
  by_cases he : γ p = act a (η p)
  · rw [he] at hW
    exact (eventually_mem_set.mpr (hg.preimage_mem_nhds hW)).mono (fun _ h _ => h)
  have h₁ := hγ.comp (f:=Prod.fst) (x:=(p,a)) continuousAt_fst
  have h₂ := hη.comp (f:=Prod.fst) (x:=(p,a)) continuousAt_fst
  have hc := squareGap_continuousAt h₁ h₂ (continuousAt_const (y:=b))
  have hd := squareGap_continuousAt h₁ h₂ continuousAt_snd
  have hl : squareGap (γ p) (η p) b < squareGap (γ p) (η p) a := by
    rw [(squareGap_zero _ _ _).mpr hb]
    exact lt_of_le_of_ne (squareGap_nonneg ..) fun h => he ((squareGap_zero ..).mp h.symm)
  exact (hc.eventually_lt hd hl).mono fun _ ht h => (not_le.mpr ht h).elim

#print axioms eventually_separate
#print axioms nearest_eventually
end ADM.Quantum.LatticeChart
