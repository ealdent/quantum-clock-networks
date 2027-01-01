import DeSitterWickVacuum

/-! # Incoming-energy control for all switched channels -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


/-- The bound from repeated time integration by parts. -/
def Rapid (e : Catalog) (B : Coeffs e) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Ordered e) (j : Signs) (M : ℝ),
    0 ≤ M → loss g.val j ≤ M →
      ‖B g j‖ * (Burst.sumK g.val)^m ≤ C * (2 + 4*M)^(m+2+3)

theorem Rapid.decay {e : Catalog} {B : Coeffs e} (h : Rapid e B) : Decay e B := by
  obtain ⟨C,_,hb⟩ := h 4
  intro M hM
  exact ⟨C*(2+4*M)^(4+2+3:ℕ),fun g j hL =>
    (le_div_iff₀ (pow_pos (Burst.sumK_pos g.val) _)).mpr (hb g j M hM hL)⟩

abbrev Channel (e : Catalog) := Ordered e × Signs × Bool

variable (e : Catalog) (B : Coeffs e) (w : Balanced e) (l : Channel e)

def ampEntry := scalar e B w.val l.2.2 l.2.1 l.1

def dest : Balanced e :=
  if h : ladder e l.1.val l.2.2 l.2.1 w.val = 0 then w else
    ⟨target e l.1.val l.2.2 l.2.1 w.val,
      (momentum_target e l.1.val l.2.2 l.2.1 w.val h).trans w.property⟩

def weight (n : ℕ) : ℝ := (1 + energy e w.val)^n

theorem weight_nonneg (n : ℕ) : 0 ≤ weight e w n := by
  have h := energy_nonneg e w.val
  unfold weight
  positivity

theorem ampEntry_eq :
    ‖ampEntry e B w l‖ = ‖B l.1 l.2.1‖ * ladder e l.1.val l.2.2 l.2.1 w.val := by
  rw [ampEntry,scalar,norm_mul,oriented_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ladder_nonneg _ _ _ _ _)]

theorem basis_entry (c t : ℝ) :
    ampEntry e B w l • prepared e c t (dest e w l) =
      onFixed e c t ⟨entry e l.1.val l.2.2 l.2.1 w.val (B l.1 l.2.1),
        entry_fixed e _ _ _ w.val w.property _⟩ := by
  rw [prepared,← map_smul]
  congr 1
  apply Subtype.ext
  change ampEntry e B w l • vector (dest e w l).val = _
  by_cases h : ladder e l.1.val l.2.2 l.2.1 w.val = 0
  · simp [ampEntry,scalar,h,entry,rung]
  · simp only [ampEntry,scalar,dest,dif_neg h,entry,rung,smul_smul]

theorem sumK_ge (g : Triad) : 1 ≤ Burst.sumK g := by
  rw [Burst.sumK]
  linarith [site_ge g.a,site_ge g.b,site_ge g.d]

theorem loss_nonneg (g : Triad) (j : Signs) : 0 ≤ loss g j := by
  have ha := siteK_pos g.a
  have hb := siteK_pos g.b
  have hd := siteK_pos g.d
  unfold loss
  split_ifs <;> positivity

theorem dest_energy :
    1 + energy e (dest e w l).val ≤ 2 * (1 + energy e w.val) * Burst.sumK l.1.val := by
  have hk := sumK_ge l.1.val
  have he := energy_nonneg e w.val
  unfold dest
  split
  · nlinarith
  · next hn =>
    rw [energy_target e w.val l.1.val l.2.2 l.2.1 hn]
    nlinarith [loss_nonneg l.1.val l.2.1]

#print axioms Rapid.decay
#print axioms basis_entry
#print axioms dest_energy
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
