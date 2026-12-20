import Formal.ClockTimeReadRange

/-!
Move a nonconstant circuit witness along any injection of slots. The lost interpolation remains impossible after adding arbitrarily many extra copies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TimeRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}
variable {k l : I} {X Y : I → Z} {U : Bool → Operator (I → Z)}
variable {K : (Z → ℂ) → Prop} {A : Finset (I → Z)}

attribute [-instance] Fintype.decidablePiFintype

variable {e : I ↪ J} {Y₀ : J → Z}


theorem carry (e : I ↪ J) (h : State ρ)
    {g : (I → Z) → ℂ} {G : (J → Z) → ℂ}
    (b : SliceRead.Conflict (PhaseDrift.frequency F) (plain ρ I) g)
    (t : ∀ i X, G (pad e i X) = g X) :
    SliceRead.Conflict (PhaseDrift.frequency F) (plain ρ J) G := by
  obtain ⟨i,p⟩ := letter h
  obtain ⟨S,c,a,m⟩ := b
  obtain ⟨v,d⟩ := SliceRead.obstruction.mpr ⟨S,Subset.refl _,c,m⟩
  obtain ⟨u,q⟩ := up e p v
  have z : ¬Reach (plain ρ J) (S.image (pad e i)) (G * op (plain ρ J) u) := by
    rintro ⟨w,r⟩
    obtain ⟨f,l⟩ := down e i ρ w
    apply d
    refine ⟨f,fun X k => ?_⟩
    rw [l,r _ (mem_image_of_mem _ k),Pi.mul_apply,t,q,Pi.mul_apply]
  obtain ⟨R,y,n,o⟩ := SliceRead.obstruction.mp ⟨u,z⟩
  refine ⟨R,n,?_,o⟩
  intro X x Y w
  obtain ⟨P,r,rfl⟩ := mem_image.mp (y x)
  obtain ⟨Q,s,rfl⟩ := mem_image.mp (y w)
  rw [energy,energy,a P r Q s]

theorem transport (e : I ↪ J) (h : State ρ) (b : Works F ρ (one k s)) :
    Works F ρ (one (e k) s) := by
  apply (criterion h).mpr
  exact carry e h ((criterion h).mp b) fun i X => by rw [singled,original,singled]

theorem target (m : Fintype.card I ≤ Fintype.card J) (k : I) (j : J) :
    ∃ e : I ↪ J, e k = j := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le m
  exact ⟨r.trans (Equiv.swap (r k) j).toEmbedding,Equiv.swap_apply_left _ _⟩

end ClockNetwork.TimeRead
