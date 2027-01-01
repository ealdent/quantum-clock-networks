import GowdyArealReductionFlow
import GowdyArealLabel

/-! # Physical oscillator labels with the orientation and the scale kept explicit -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

open Set
variable {x y : Chart} {ψ η : Field} {S T : ℝ}

open Weyl UV

def oscillators (d : Data) (i : ℕ) : Label :=
  ⟨√(freq i) * (coordinates d.g).1 i,(coordinates d.p).1 i / √(freq i),
   √(freq i) * (coordinates d.g).2 i,(coordinates d.p).2 i / √(freq i)⟩

def convertLabel (ε L : ℝ) (z : Label) : Label :=
  ⟨√L*z.q,ε*√L*z.p,√L*z.r,ε*√L*z.s⟩

def oriented (ε : ℝ) (M : Step) : Step := ⟨M.a,ε*M.b,ε*M.c,M.d⟩

theorem convert_pair (hL : 0 < L) (ε : ℝ) (z w : Label) :
    Label.symp (convertLabel ε L z) (convertLabel ε L w) = ε * L * Label.symp z w := by
  simp only [convertLabel,Label.symp]
  linear_combination (ε * (z.p*w.q - z.q*w.p + (z.s*w.r-z.r*w.s))) * sq_sqrt hL.le

theorem convert_transfer (hε : ε^2 = 1) (L : ℝ) (M : Step) (z : Label) :
    convertLabel ε L (Label.transfer M z) =
      Label.transfer (oriented ε M) (convertLabel ε L z) := by
  rcases sq_eq_one_iff.mp hε with h|h <;> rw [h] <;>
    simp only [convertLabel,Label.transfer,oriented,Step.top,Step.bot] <;> congr 1 <;> ring

theorem normalized_read (hd : Trace d (R/L) φ) (hL : 0 < L)
    (hR : 0 < R) (ε : ℝ) (i : ℕ) :
    oscillators (normalize ε L R d) i =
      convertLabel ε L (ArealLabel.read (R/L) d i) := by
  have hc (θ : ℕ → ℝ) := ArealCanonical.scaled_coefficients hL hR hd ε θ i
  have hq (θ : ℕ → ℝ) := (hc θ).1
  have hp (θ : ℕ → ℝ) := (hc θ).2
  simp_rw [(traces hd ε).1] at hq
  simp_rw [(traces hd ε).2] at hp
  simp only [oscillators,coordinates,hq,hp,convertLabel,ArealLabel.read]
  have hv (x : ℝ) :
      ε * √L * freq i * x / √(freq i) = ε * √L * (√(freq i)*x) := by
    apply (div_eq_iff (Real.sqrt_pos.mpr (freq_pos i)).ne').mpr
    linear_combination -(ε * √L * x) * sq_sqrt (freq_pos i).le
  rw [hv,hv]
  congr 1 <;> ring

theorem from_chart (h : Realizes ε L R x φ γ) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (i : ℕ) :
    oscillators x.data i =
      convertLabel ε L (ArealLabel.read (R/L) (snapshot h.dev.field (div_pos hR hL)) i) := by
  have k := normalized_read h.dev.trace hL hR ε i
  rw [(invert hε hL hR _).2] at k
  exact k.trans (congrArg (fun a => convertLabel ε L (ArealLabel.read (R/L) a i))
    (h.dev.trace.eq (snapshot_trace h.dev.field (div_pos hR hL)) (div_pos hR hL) (fun _ _ => rfl)))

#print axioms convert_pair
#print axioms convert_transfer
#print axioms normalized_read
#print axioms from_chart

end ADM.Gowdy.ArealReduction
