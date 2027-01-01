import OrderFamilyResidual
import MellinBoundaryWave

/-! # Extracting the boundary state from one superposed interacting solution -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

namespace Lifted

variable (P : Lifted B) (i : ℕ) (b d : ℂ) {z : Q}

open HalfFock (P embed)
open ShapeTime (Regular reference)
open Mellin (value normalization)

def strip (B : Theory) (w : Q → ℂ) (z : Q) (t : ℝ) :=
  w (path z t) / factor B (path z t)

def sample (B : Theory) (w : Q → ℂ) (t : ℝ) (z : Q) :=
  evenPart B (strip B w z) t + oddPart B (strip B w z) t

theorem pattern (hz : Regular z) :
    Pattern B (strip B (P.answer i b d []) z) b (d * value B.m (rateH B.c) z) := by
  have u : Tendsto (fun t => rotate B t * (P.low i (path z t) - 1)) atTop (𝓝 0) :=
    (remove_unit (rotate_norm B)).mpr (by simpa using (P.low_limit i z).sub_const 1)
  have k := (u.const_mul b).add ((P.high_limit i hz).const_mul d)
  rw [mul_zero,zero_add] at k
  refine k.congr' (Eventually.of_forall fun t => ?_)
  simp only [strip,answer,mul_div_cancel_left₀ _ (factor_ne _ _),empty]
  ring

theorem sample_limit (hm : 0 < B.m) (hz : Regular z) :
    Tendsto (fun t => sample B (P.answer i b d []) t z) atTop
      (𝓝 (b + d * value B.m (rateH B.c) z)) :=
  ((P.pattern i b d hz).even hm).add ((P.pattern i b d hz).odd hm)

theorem branch_ne (B : Theory) : B.c ≠ 0 := fun e => by
  have h := B.wave
  rw [e,mul_zero] at h
  norm_num at h

theorem recover (hm : 0 < B.m) (hz : Regular z) (v : HalfFock.P) :
    (∀ h, Tendsto (fun t => sample B (P.answer i b d []) t
        (Retarded.fixed z (HalfFock.Oscillator.amp B.m • (nu z * h)))) atTop (𝓝 (v.val h))) ↔
    v = Mellin.rawSection B.m B.c b d z :=
  Mellin.rawSection_limit (F := sample B (P.answer i b d [])) hm (branch_ne B) hz b d
    (fun φ => P.sample_limit i b d hm (Mellin.fixed_regular hz φ)) v

#print axioms pattern
#print axioms sample_limit
#print axioms recover

end Lifted
end Family
end Order

end ADM.Quantum.Response
