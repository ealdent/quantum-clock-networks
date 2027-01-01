import TorusOsgoodSample
import TorusOsgoodJetModes

/-! # Changing finitely many labels leaves the complementary chart tail fixed -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 170000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


theorem embed_put (h : R ⊆ S) (z : AllMode → ℂ) (x : Mode R → ℂ) :
    put (embed R) z x ∘ embed S = put (modeIn h) (z ∘ embed S) x := by
  funext i
  by_cases hi : i ∈ range (modeIn h)
  · obtain ⟨j,rfl⟩ := hi
    rw [Function.comp_apply,AntiWick.Infinite.embed_grow,put_image,put_image]
  have hn : embed S i ∉ range (embed R) := by
    rintro ⟨j,hj⟩
    exact hi ⟨j, (embed S).injective ((AntiWick.Infinite.embed_grow h j).trans hj)⟩
  rw [Function.comp_apply,put_outside _ _ _ hn,put_outside _ _ _ hi]
  rfl

theorem outside_label {i : Site} (hi : i ∉ R) (d : Bool) (z : AllMode → ℂ) (x : Mode R → ℂ) :
    put (embed R) z x (.inr (i,d)) = z (.inr (i,d)) := by
  apply put_outside
  rintro ⟨j,hj⟩
  rcases j with j|⟨j,b⟩
  · cases hj
  exact hi ((show j.val = i from congrArg Prod.fst (Sum.inr.inj hj)) ▸ j.property)

theorem keep_sub {x y : LatticeAtlas.Sequence} (h : R ⊆ S)
    (hx : ∀ i, LatticeAtlas.site i ∉ R → x i = y i) :
    TorusAtlas.keep S x - TorusAtlas.keep R x = TorusAtlas.keep S y - TorusAtlas.keep R y := by
  ext i
  simp only [BoundedContinuousFunction.sub_apply,TorusAtlas.keep_apply]
  by_cases hi : LatticeAtlas.site i ∈ R
  · simp only [if_pos (h hi),if_pos hi,sub_self]
  rw [hx i hi]

theorem cutoff_sub {x y : ChartState} (h : R ⊆ S)
    (hx : ∀ i, LatticeAtlas.site i ∉ R → x.2.1.2 i = y.2.1.2 i ∧ x.2.2.2 i = y.2.2.2 i) :
    cutoff S x - cutoff R x = cutoff S y - cutoff R y := by
  simp only [TorusAtlas.cutoff_apply,Prod.mk_sub_mk,sub_self]
  rw [keep_sub (x:=x.2.1.2) (y:=y.2.1.2) h (fun _ hi => (hx _ hi).1),
    keep_sub (x:=x.2.2.2) (y:=y.2.2.2) h (fun _ hi => (hx _ hi).2)]

theorem complement_data (ρ : TorusQuantum.Width) (ha : 0 < a)
    (h : R ⊆ S) (t : ℝ) (z : AllMode → ℂ) (x : Mode R → ℂ) :
    cutoff S (data frame ρ ha frame.unit t (put (embed R) z x)) -
      cutoff R (data frame ρ ha frame.unit t (put (embed R) z x)) =
    cutoff S (data frame ρ ha frame.unit t z) - cutoff R (data frame ρ ha frame.unit t z) := by
  have out (i : TensorForm.Index) (hi : LatticeAtlas.site i ∉ R) :
      (data frame ρ ha frame.unit t (put (embed R) z x)).2.1.2 i =
        (data frame ρ ha frame.unit t z).2.1.2 i ∧
      (data frame ρ ha frame.unit t (put (embed R) z x)).2.2.2 i =
        (data frame ρ ha frame.unit t z).2.2.2 i := by
    simp only [data,TorusAtlas.Clip.bound_wave,TorusAtlas.Clip.rawQ,TorusAtlas.Clip.rawP,
      TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,outside_label hi,and_self]
  exact cutoff_sub h out

#print axioms complement_data
end ADM.Quantum.Osgood
