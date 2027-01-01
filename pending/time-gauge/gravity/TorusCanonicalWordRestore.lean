import TorusCanonicalWordJoint
/-! # Deterministic loops restore the actual arriving field -/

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


/-- True designates port zero. -/
def mark (d : Bool) (y : ↥neutral) : Ports ↥neutral :=
  if d then join y 0 else join 0 y

theorem mark_sub (d : Bool) (x y : ↥neutral) : ‖mark d x - mark d y‖ = ‖x-y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  cases d
  · change ‖join ((0:↥neutral) - 0) (x-y)‖^2 = _
    rw [ADM.Slice.Block.join_sq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  change ‖join (x-y) ((0:↥neutral) - 0)‖^2 = _
  rw [ADM.Slice.Block.join_sq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

def Exact (b : Trial) (l v : Word) (α : ℝ) (d : Bool) : Prop :=
  ∀ x : Fock.Space, ‖x‖ = 1 →
    ‖output (pair b) l v α true x‖^2 = (if d then 1 else 0)

def Returns (b : Trial) (l v : Word) (α : ℝ) (d : Bool) (ζ : ℂ) : Prop :=
  ∀ x : Fock.Space, output (pair b) l v α true x = (if d then ζ • x else 0) ∧
    output (pair b) l v α false x = (if d then 0 else ζ • x)

theorem reverses {d : Bool} (hl : Loop l) (hv : Loop v) (he : Exact b l v α d) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Returns b l v α d ζ := by
  obtain ⟨z,hz⟩ := restore (pair b) hl hv α true
  obtain ⟨r,hr⟩ := restore (pair b) hl hv α false
  have hs := he _ Fock.ground_norm
  have ht := (together hl hv).complete (pair b) α (Fock.embed Fock.ground)
  rw [hz,norm_smul,Fock.ground_norm,mul_one] at hs
  rw [hz,hr,norm_smul,norm_smul,Fock.ground_norm,mul_one,mul_one,one_pow] at ht
  cases d
  · have h₁ : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have h₂ : ‖r‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [h₁,norm_zero] at ht; linarith)
    exact ⟨r,h₂,fun x => by rw [hz,hr,h₁,zero_smul]; exact ⟨rfl,rfl⟩⟩
  have h₁ : ‖z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow];exact hs)
  have h₂ : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [h₁] at ht;linarith))
  exact ⟨z,h₁,fun x => by rw [hz,hr,h₂,zero_smul]; exact ⟨rfl,rfl⟩⟩

variable {d : Bool} {ζ : ℂ} {W : Built P h n b}
  {t : Reading a} {x : Fock.Space} {y : ↥neutral}

theorem Agrees.restore (hg : Agrees W l v α β t x y ε)
    (hr : Returns b l v α d ζ) (hz : ‖ζ‖ = 1) :
    ‖circuit W l v α (join (arrived ρ w h β t y) 0) -
      mark d (ζ • arrived ρ w h β t y)‖ < ε + ‖y - P.initial h x‖ := by
  have hs := hg.state
  have hh :
      join (compareAt P h β t (result b l v α true s c t x))
           (compareAt P h β t (result b l v α false s c t x)) =
         mark d (ζ • P.launched h β t x) := by
    rw [result,result,(hr _).1,(hr _).2]
    cases d <;> simp only [mark,Bool.false_eq_true,↓reduceIte,map_zero,map_smul,compare_input]
  rw [hh] at hs
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (mark d (ζ • P.launched h β t x)) _).trans_lt (add_lt_add_of_lt_of_le hs ?_)
  rw [mark_sub,← smul_sub,norm_smul,hz,one_mul,norm_sub_rev,arrived_dist]

theorem Agrees.prob (hg : Agrees W l v α β t x y ε) (hx : ‖x‖ = 1)
    (he : Exact b l v α d) :
    |ev (arrived ρ w h β t y) (effect W l v α 0) - (if d then 1 else 0)| < ε := by
  have hs := hg.law 0
  change |ev _ _ - ‖output (pair b) l v α true (Fock.flow (elapsed s c t) x)‖^2| < ε at hs
  rw [he _ ((free_norm _ _).trans hx)] at hs
  exact hs

#print axioms mark_sub
#print axioms reverses
#print axioms Agrees.restore
#print axioms Agrees.prob

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
