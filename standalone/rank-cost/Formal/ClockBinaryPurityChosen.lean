import Formal.ClockBinaryPurityEnergy

/-!
Retain the pointer and flag profile of the second endpoint.
This allows us to certify two orthogonal contributions to each
pooled state without enlarging the system or the ticket list.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryPurity
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Challenge Storage Selection Spectrum
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (A B : Family (ZMod d) X) (φ ψ : Source d)

variable {F : Operator (Device d X)} {E : ℝ} (h : Conserving A B F E)
variable (u : weight φ = 1) (t : weight ψ = 1) (a : ℝ)
include u t h

theorem chosen {w : Device d X → ℂ} (v : Eigen F E w) (p : weight w = 1)
    {r x y : ℝ} (g : Spectrum.Rate (initialState A B) w r)
    (m : Lit 0 0 r x) (n : Lit 0 0 r y) :
    ∃ L : Link (Offset.joint A B φ ψ F a) (lamp d X),
    L.gap = a*(x-y) ∧ ∃ f, L.v = Spectrum.mode A B φ ψ w f := by
  obtain ⟨f,i,e⟩ := bright m
  obtain ⟨z,j,l⟩ := bright n
  have b : φ ≠ 0 := by rw [Ne,← weight_zero,u];norm_num
  have c : ψ ≠ 0 := by rw [Ne,← weight_zero,t];norm_num
  have d : w ≠ 0 := by rw [Ne,← weight_zero,p];norm_num
  refine ⟨⟨_,_,_,_,joint A B φ ψ h v u t g a x f i,joint A B φ ψ h v u t g a y z j,
    Storage.visible A B φ ψ w b c d e l⟩,?_,z,rfl⟩
  simp only [Link.gap]
  ring

theorem two (w : Device d X → ℂ) (b : Eigen F E w) (p : weight w = 1)
    (j : dot (initialState A B) w = 0) :
    ∃ U V : Link (Offset.joint A B φ ψ F a) (lamp d X),
      U.gap = a*gaps 0 ∧ V.gap = a*gaps 3 ∧ apart U V := by
  have l : weight (initialState A B) = 1 := signal_unit ..
  have m : Spectrum.Rate (initialState A B) (initialState A B) 0 := by
    simp [Spectrum.Rate,dot_self,l]
  have n : Spectrum.Rate (initialState A B) w 1 := by simp [Spectrum.Rate,j]
  obtain ⟨U,t₁,f,e⟩ := chosen A B φ ψ h u t a h.init l m
    (lit0 ((roots0.1 _).mpr (Or.inl rfl))) base_lit
  obtain ⟨V,t₂,z,q⟩ := chosen A B φ ψ h u t a b p n
    (lit1 ((roots1.1 _).mpr (Or.inl rfl)))
    (lit1 ((roots1.1 _).mpr (Or.inr (Or.inr rfl))))
  refine ⟨U,V,by rw [sub_zero] at t₁; exact t₁,t₂,?_⟩
  rw [apart,e,q]
  exact ⟨mode_dot _ _ _ _ _ _ _ _ j,lit_dot _ _ _ _ _ _ _ _ j⟩

end ClockNetwork.BinaryPurity
