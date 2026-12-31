import SliceWeylBandPacket

/-! # Positive-frequency slab correlations with reference energy. -/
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

/-- Matrix element with an additional free phase χ from the reference waves. -/
def atom (p : Profile δ) (q : Profile ε) (r t x y : ℝ)
    (χ : Momentum → ℝ) (m : Mode) :=
  conj (slab p r x m) * phase (χ m.1) * slab q t y m

def ray (p : Profile δ) (W : ℤ → ℝ) (z : ℝ) (n : ℤ) : ℂ :=
  ((p.a n / rate n : ℝ):ℂ) * phase (W n + n*z)

def gain (p : Profile δ) := 4 * (p.a 1)^2

theorem gain_pos (p : Profile δ) : 0 < gain p := mul_pos (by norm_num) (pow_pos p.one _)

theorem atom_sum (p : Profile δ) (q : Profile ε) (r t x y : ℝ) (χ : Momentum → ℝ) :
    Summable (atom p q r t x y χ) := by
  refine Summable.of_norm_bounded (Fock.overlap_sum (slab_sum p r x) (slab_sum q t y)).norm
    (fun m => ?_)
  simp only [atom,norm_mul,phase_norm,mul_one,le_refl]

theorem atom_eval (p : Profile δ) (q : Profile ε) (r t x y : ℝ) (χ : Momentum → ℝ)
    (n : ℤ) (b : Bool) (d : Fin 2) :
    atom p q r t x y χ (inject (n,b,d)) =
      ((amplitude (p.combine q) (mode n b) d (E 0 0) *
        amplitude (p.combine q) (mode n b) d (E 0 0):ℝ):ℂ) *
        phase ((rate n*(t-r) + χ (mode n b)) + n*(x-y)) := by
  rw [atom,slab_mode,slab_mode,← signal_mul _ (combine_area p q)]
  simp only [map_mul,Complex.conj_ofReal,← phase_neg,Complex.ofReal_mul]
  rw [show (rate n*(t-r) + χ (mode n b)) + n*(x-y) =
    -(rate n*r - n*x) + χ (mode n b) + (rate n*t - n*y) by ring,phase_add,phase_add]
  simp only [inject]
  ring

theorem atom_polarizations (p : Profile δ) (q : Profile ε) (r t x y : ℝ)
    (χ : Momentum → ℝ) (W : ℤ → ℝ)
    (h : ∀ n b, rate n*(t-r) + χ (mode n b) = W n) (n : ℤ) (b : Bool) :
    ∑' d, atom p q r t x y χ (inject (n,b,d)) =
      ((gain (p.combine q) / 2 : ℝ):ℂ) * ray (p.combine q) W (x-y) n := by
  simp only [tsum_fintype,atom_eval,← Finset.sum_mul,← Complex.ofReal_sum,h]
  change ((pair (p.combine q) (E 0 0) (E 0 0) (mode n b):ℝ):ℂ) *
    phase (W n + n*(x-y)) = _
  rw [pair_00,ray,gain]
  push_cast
  ring
theorem atom_total (p : Profile δ) (q : Profile ε) (r t x y : ℝ)
    (χ : Momentum → ℝ) (W : ℤ → ℝ)
    (h : ∀ n b, rate n*(t-r) + χ (mode n b) = W n) :
    ∑' m, atom p q r t x y χ m =
      (gain (p.combine q):ℂ) * ∑' n, ray (p.combine q) W (x-y) n := by
  have hs := (atom_sum p q r t x y χ).comp_injective inject_injective
  rw [← inject_injective.tsum_eq (f:=atom p q r t x y χ)
    (by
      intro m hm
      by_contra hout
      exact hm (by simp only [atom,slab_outside _ _ _ hout,map_zero,zero_mul]))]
  change ∑' j, (atom p q r t x y χ ∘ inject) j = _
  rw [hs.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [(hs.prod_factor n).tsum_prod]
  simp only [Function.comp_apply,atom_polarizations p q r t x y χ W h,
    tsum_fintype,Fintype.sum_bool,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

#print axioms gain_pos
#print axioms atom_sum
#print axioms atom_eval
#print axioms atom_polarizations
#print axioms atom_total

end Tidal.Recoil

end ADM.Slice
