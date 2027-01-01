import SliceWeylBandSheet
import SliceWeylCompensateField

/-! # A transverse gravitational reading on states without axis excitations. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

/-- Smear E₀₀ with the real transverse profile and center at x e₀. -/
def slab (p : Profile δ) (t x : ℝ) (m : Mode) : ℂ :=
  if mask m.1 then packet p (E 0 0) t (place x) m else 0

theorem slab_sum (p : Profile δ) (t x : ℝ) : Summable (fun m => ‖slab p t x m‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_)
    (packet_sum p (E 0 0) t (place x))
  by_cases h : mask m.1
  · simp [slab,h]
  · rw [slab,if_neg h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem slab_zero (p : Profile δ) (t x : ℝ) : Fock.OffAxis (slab p t x) := by
  rintro ⟨k,d⟩ ⟨i,hi⟩
  have h : ¬mask k := by
    rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;>
      rcases eq_or_ne (1:I) i with he|he
    · subst i; simpa [h2] using hi 2 (by decide)
    · simpa [h1] using hi 1 he
    · subst i; simpa [h2] using hi 2 (by decide)
    · simpa [h1] using hi 1 he
  exact if_neg h

theorem slab_mode (p : Profile δ) (t x : ℝ) (n : ℤ) (b : Bool) (d : Fin 2) :
    slab p t x (inject (n,b,d)) =
      phase (rate n*t - n*x) * (signal p (mode n b) d (E 0 0):ℂ) := by
  simp only [slab,inject,mode_mask,↓reduceIte,packet,mode_rate,mode_angle]

theorem slab_outside (p : Profile δ) (t x : ℝ) {m : Mode} (h : m ∉ Set.range inject) :
    slab p t x m = 0 := by
  refine if_neg (fun hm => h ?_)
  obtain ⟨b,hb⟩ := (masked_iff m.1).mp hm
  exact ⟨(m.1 0,b,m.2),Prod.ext hb.symm rfl⟩
#print axioms slab_sum
#print axioms slab_zero
#print axioms slab_mode
#print axioms slab_outside

end Tidal.Recoil

end ADM.Slice
