import Formal.ClockStorageStored

/-!
Realize each selected pair twice, first for the preparation term
and then for the full law with arbitrary free bank multiplicities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Spectrum Selection
def Seen (t : ℝ) :=
  ∃ (a b r : Bool) (x y : ℝ), Lit (bit a) (bit b) (bit r) x ∧
    Lit (bit a) (bit b) (bit r) y ∧ t = x-y

variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (h : weight φ = 1) (k : weight ψ = 1) (hd : 2 ≤ d)
include h k hd

theorem link {t : ℝ} (q : Seen t) :
    ∃ L : Link (Offset.law A B φ ψ) (lamp d X), L.gap = t := by
  obtain ⟨a,b,r,x,y,m,n,rfl⟩ := q
  letI : Fact (1 < d) := ⟨hd⟩
  have j : weight (initialState A B) = 1 := signal_unit ..
  obtain ⟨⟨⟨p,_⟩,_⟩,_⟩ := Spectrum.active (initialState A B) (by rw [Ne,← weight_zero,j];norm_num)
  letI : Nonempty X := ⟨p⟩
  obtain ⟨α,u,f⟩ := directions φ h a
  obtain ⟨β,v,g⟩ := directions ψ k b
  obtain ⟨w,c,l⟩ := directions (initialState A B) j r
  obtain ⟨s,e,d₁⟩ := bright m
  obtain ⟨z,i,d₂⟩ := bright n
  exact ⟨⟨_,_,x,y,Spectrum.lift s A B φ ψ h k f g l x e,
    Spectrum.lift z A B φ ψ h k f g l y i,visible A B α β w u v c d₁ d₂⟩,rfl⟩

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ) (s : SymmetricOp G)
include s in
theorem physical {t : ℝ} (q : Seen t) :
    ∃ L : Link (Apparatus.system φ ψ P a) (lamp d (Bank d X)), L.gap = a*t := by
  have e := Offset.conserves P s d
  obtain ⟨L,b⟩ := link (left P d) (right P d) φ ψ h k hd q
  obtain ⟨M,g⟩ := scaled L sharp.herm
    (Flag.free _ (Register.independentOp (copies G (Slots d))))
    (Offset.symmetric _ _ φ ψ) (Offset.commutes _ _ _ e φ ψ) (lift_sym _ e.herm) a
  exact ⟨M,g.trans (by rw [b])⟩

end ClockNetwork.Storage
