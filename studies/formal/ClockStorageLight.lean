import Formal.ClockStorageMinimum

/-!
The target projector inspects the completion bit on the entire
physical space. It is diagonal in the displayed flag basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Monitor
def lamp (d : ℕ) (X : Type) [NeZero d] :=
  applyFace (d:=d) (fun f _ => if f then 1 else 0) X

omit [Fintype X] in
theorem lamp_at (u : Space d X → ℂ) (p : Choice d) (l : Flags) (z : Device d X) :
    lamp d X u (p,l,z) = if l.2.2 then u (p,l,z) else 0 := by
  change (Complex.ofReal (if l.2.2 then (1:ℝ) else 0)) * u (p,l,z) = _
  split <;> simp

theorem sharp : Sharp (lamp d X) := by
  refine ⟨apply_sym _,fun u => ?_⟩
  funext ⟨p,l,z⟩
  simp only [lamp_at]
  split <;> rfl

open Reservoir
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
abbrev sizesOf := sizes (Apparatus.system φ ψ P a) (lamp d (Bank d X))
abbrev need := least (Apparatus.system φ ψ P a) (lamp d (Bank d X))
include s f l

theorem can_read {ε : ℝ} (i : 0 < ε) (j : ε ≤ 1/2) :
    (sizesOf φ ψ P a ε).Nonempty ∧ (need φ ψ P a ε:ℝ)*ε^9 ≤ 40230*10^9 := by
  letI : NeZero (Reservoir.length 2 (2*ε)) :=
    ⟨(length_pos 2 _ (by positivity : 0 < 2*ε) (by linarith)).ne'⟩
  have h := Offset.conserves P s d
  obtain ⟨w,e⟩ := upper a (Offset.symmetric (left P d) (right P d) φ ψ)
    (Spectrum.label _ _ _ _ f l) (lift_sym _ h.herm) (Offset.commutes _ _ _ h φ ψ).symm
    sharp (Flag.free _ (Register.independentOp (copies G (Slots d)))).symm i j
  exact ⟨⟨_,eligible _ w⟩,(mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (no_more _ w)) (by positivity)).trans e⟩

theorem certificate (L : Fin 18 → Link (Apparatus.system φ ψ P a) (lamp d (Bank d X)))
    (g : independent L) : order (Apparatus.system φ ψ P a) (lamp d (Bank d X)) 9 := by
  refine ⟨_,40230*10^9,positive L,by norm_num,?_⟩
  intro ε i j
  obtain ⟨h,e⟩ := can_read φ ψ P a s f l i j
  exact ⟨best h,no_less (system_herm φ ψ P a s) sharp L g 9 (by simp) h i,e⟩

end ClockNetwork.Storage
