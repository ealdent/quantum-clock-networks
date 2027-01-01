import TorusCanonicalWordJointUniform
/-! # A universal slowly growing coherent word budget -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


/-- The cutoff is fixed before selecting the compact preparation set or the graphs.
At level n we permit any trial fitting box n at unit command strength. -/
def Capacity (P : Apparatus ρ w D) (N M : ℝ → ℕ) : Prop :=
  ∀ K : Set Fock.Space, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits (M h) 1 (M h) b → ∀ W : Built P h (N h) b,
      ∀ β, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ l : Word, l.length ≤ M h → peak l ≤ 1 →
        ‖path W l (compareAt P h β t x) - compareAt P h β t (l.play (pair b) x)‖ < ε

private structure Run (P : Apparatus ρ w D) (N : ℝ → ℕ) where
  h : ℝ
  b : Trial
  W : Built P h (N h) b
  β : ScaleTT.Frame
  ok : Pair.Matched s β
  t : Reading a
  l : Word

private def Run.active (u : Run P N) (n : ℕ) (h : ℝ) : Prop :=
  u.h = h ∧ Fits n 1 n u.b ∧ u.l.length ≤ n ∧ peak u.l ≤ 1

private def Run.gap (u : Run P N) (v : Fock.Space) : ℝ :=
  ‖path u.W u.l (compareAt P u.h u.β u.t v) -
    compareAt P u.h u.β u.t (u.l.play (pair u.b) v)‖

private theorem Run.lip (u : Run P N) (x y : Fock.Space) :
    u.gap x ≤ u.gap y + 2 * dist x y := by
  let L := (compareAt P u.h u.β u.t).toContinuousLinearMap
  exact Kick.gap_lip (P:=path u.W u.l ∘L L) (Q:=L ∘L u.l.play (pair u.b))
    (fun z => (Causal.apply_norm (path_unitary u.W u.l) _).trans
      ((compareAt P u.h u.β u.t).norm_map z))
    (fun z => ((compareAt P u.h u.β u.t).norm_map _).trans (Word.norm_play _ _ _)) x y

theorem Uniform.capacity (hU : Uniform P N) :
    ∃ M : ℝ → ℕ, Tendsto M (𝓝[>] 0) atTop ∧ Capacity P N M := by
  classical
  letI := physical_countable
  letI : SecondCountableTopology Fock.Space :=
    (P.initial 0).isometry.isEmbedding.secondCountableTopology
  let err := fun n h (u : Run P N) x => if u.active n h then u.gap x else 0
  have hl : ∀ n h u x v, err n h u x ≤ err n h u v + 2 * dist x v := by
    intro n h u x v
    unfold err
    split_ifs
    · exact u.lip x v
    positivity
  have hp : ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, err n h u x < ε := by
    intro n x ε he
    filter_upwards [hU.paths (isCompact_singleton (x:=x)) n n 1 n he] with h hh u
    unfold err
    split_ifs with ho
    · rcases ho with ⟨rfl,hb,h₁,h₂⟩
      exact hh u.b hb u.W u.β u.ok u.t x rfl u.l h₁ h₂
    exact he
  obtain ⟨M,hM,hf⟩ := chooseScale err hl hp
  refine ⟨M,hM,fun K hK ε he => ?_⟩
  filter_upwards [hf K hK ε he] with h hh b hb W β hm t x hx l hl hd
  let u : Run P N := ⟨h,b,W,β,hm,t,l⟩
  have hi := hh u x hx
  have hok : u.active (M h) h := ⟨rfl,hb,hl,hd⟩
  rw [show err (M h) h u x = u.gap x from if_pos hok] at hi
  exact hi

#print axioms Uniform.capacity

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
