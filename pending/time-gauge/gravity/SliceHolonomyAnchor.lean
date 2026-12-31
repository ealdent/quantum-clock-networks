import SliceHolonomyCone

/-! # Exact obstruction to a common anchor for local event readings -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

namespace Transport
variable (T : Transport E)

def channel (O A : Surface) (D : Readout Ω E) : Readout Ω E where
  avg := {
    toFun p := T.across O A (D.avg p)
    map_add' := by
      intro p q
      ext v
      simp only [across_apply,map_add,ContinuousLinearMap.add_apply]
    map_smul' := by
      intro c p
      ext v
      simp only [across_apply,map_smul,ContinuousLinearMap.smul_apply,
        RingHom.id_apply,← Complex.coe_smul]
    cont := by unfold across; fun_prop }
  one := by
    change T.across O A (D.avg 1) = 1
    rw [D.one]; ext v
    simp [across_apply,T.undo]
  self p := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    change ⟪T.across O A (D.avg p) v,w⟫_ℂ = ⟪v,T.across O A (D.avg p) w⟫_ℂ
    rw [← (T.move A O).inner_map_map (T.across O A (D.avg p) v) w,
      ← (T.move A O).inner_map_map v (T.across O A (D.avg p) w),
      across_apply,across_apply,T.undo,T.undo]
    exact (D.self p).isSymmetric _ _
  pos p hp v := by
    change 0 ≤ (⟪v,T.across O A (D.avg p) v⟫_ℂ).re
    rw [← (T.move A O).inner_map_map v (T.across O A (D.avg p) v),across_apply,T.undo]
    exact D.pos p hp _

def Represents (U : Set Surface) (M : Surface → X → Readout Ω E)
    (O : Surface) (D : V → Readout Ω E) : Prop :=
  ∀ A ∈ U, ∀ x p, (D (A x)).avg p = T.across O A ((M A x).avg p)

def Centralizes (U : Set Surface) (M : Surface → X → Readout Ω E) (O : Surface) : Prop :=
  ∀ A ∈ U, ∀ G ∈ U, ∀ x y, A x = G y → ∀ p,
    Commute ((M A x).avg p) (T.loop O A G)

open Classical in
def select (U : Set Surface) (M : Surface → X → Readout Ω E) (O : Surface)
    (e : V) : Readout Ω E :=
  if h : ∃ b : Surface × X, b.1 ∈ U ∧ b.1 b.2 = e then
    T.channel O h.choose.1 (M h.choose.1 h.choose.2)
  else M 0 0

/-- A specific spacetime readout obtained from horizontal representatives. -/
def horizontalRead (M : Surface → X → Readout Ω E) (O : Surface)
    (e : V) : Readout Ω E := T.channel O (horizontal e.1) (M (horizontal e.1) e.2)

variable {T} {O : Surface}

theorem Centralizes.selected (hc : T.Coherent U M) (hh : T.Centralizes U M O) :
    T.Represents U M O (T.select U M O) := by
  intro A ha x p
  have h : ∃ b : Surface × X, b.1 ∈ U ∧ b.1 b.2 = A x := ⟨(A,x),ha,rfl⟩
  rw [select,dif_pos h]
  exact ((hc.loop_iff ha h.choose_spec.1 h.choose_spec.2.symm O p).mpr
    (hh _ ha _ h.choose_spec.1 _ _ h.choose_spec.2.symm p)).symm

/-- The iff concerns representatives transported by the designated
anchor paths. It does not preclude different choices of comparison. -/
theorem Coherent.represents_iff (hc : T.Coherent U M) (O : Surface) :
    (∃ D : V → Readout Ω E, T.Represents U M O D) ↔ T.Centralizes U M O := by
  constructor
  · rintro ⟨D,hD⟩ A ha G hg x y hxy p
    apply (hc.loop_iff ha hg hxy O p).mp
    rw [← hD A ha,← hD G hg,hxy]
  · exact fun h => ⟨_,Centralizes.selected hc h⟩

/-- Only the local readings of matching horizontal jets are relevant
to the spacelike test in a fixed anchor. -/
def HorizontalLoops (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (O : Surface) : Prop :=
  ∀ t, horizontal t ∈ U → ∀ B ∈ U, ∀ x, jet B x = jet (horizontal t) x →
    ∀ f, Events.LocalAt F (jet (horizontal t) x) f →
      Commute ((M (horizontal t) x).avg f) (T.loop O (horizontal t) B)

theorem Coherent.horizontal_iff (hc : T.Coherent U M) (F : Ω → Frame) (O : Surface) :
    T.HorizontalLoops U F M O ↔
      ∀ t, horizontal t ∈ U → ∀ B ∈ U, ∀ x, jet B x = jet (horizontal t) x →
        ∀ f, Events.LocalAt F (jet (horizontal t) x) f →
          (T.horizontalRead M O (t,x)).avg f = T.across O B ((M B x).avg f) := by
  constructor
  · intro h t ht B hb x hx f hf
    have he : horizontal t x = B x := congrArg Prod.fst hx.symm
    exact (hc.loop_iff ht hb he O f).mpr (h t ht B hb x hx f hf)
  · intro h t ht B hb x hx f hf
    have he : horizontal t x = B x := congrArg Prod.fst hx.symm
    exact (hc.loop_iff ht hb he O f).mp (h t ht B hb x hx f hf)

end Transport

open LocalAction.Torus (EU spatial)
variable {O : Surface} {b a : ℝ}

/-- In a common anchor, the local loop condition suffices. There is no
requirement on the action of any loop on untested operators. -/
theorem ViaCone.anchored (hv : ViaCone F T M b a) (hc : T.Coherent (EU F spatial) M)
    (hl : T.HorizontalLoops (EU F spatial) F M O) :
    Events.Cone F (T.horizontalRead M O) b a := by
  intro x y s t hsb hts f g hf hg
  obtain ⟨hs,ht,B,hB,hx,hy,hr⟩ := hv x y s t hsb hts
  have hp := (hc.horizontal_iff F O).mp hl
  rw [hp _ hs _ hB x hx f hf,hp _ ht _ hB y hy g hg,T.across_commute]
  have he := hr hf hg
  have hx' : horizontal s x = B x := congrArg Prod.fst hx.symm
  have hy' : B y = horizontal t y := congrArg Prod.fst hy
  rwa [hc.eq hB ht hy',← hc.eq hs hB hx',T.across_commute] at he

#print axioms Transport.channel
#print axioms Transport.Coherent.represents_iff
#print axioms Transport.Coherent.horizontal_iff
#print axioms ViaCone.anchored
end ADM.Slice.Holonomy
