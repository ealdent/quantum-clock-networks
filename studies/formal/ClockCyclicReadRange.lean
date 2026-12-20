import Formal.ClockCyclicReadCount

/-!
All strictly positive mode weights give the same column space. Each normalized mode is an eigenvector with its assigned probability as eigenvalue.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}
variable {u : Fin r → ℝ} {z : I → Site d → ℂ}
variable {R : Operator (Site d)} {B : I → Operator (Site d)}


theorem decomposition (w : Fin r → ℝ) (v : Site d → ℂ) :
    op (source d w) v = BandClock.packet d (fun i =>
      Complex.ofReal (w i/d) * dot (atom d i.val) v) := by
  funext x
  simp only [BinarySign.apply,source,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,BandClock.packet,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,dot,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eigen (h : r ≤ d) (w : Fin r → ℝ) (k : Fin r) :
    op (source d w) (atom d k.val) = (w k:ℂ) • atom d k.val := by
  rw [decomposition,BandClock.packet,sum_eq_single_of_mem k (mem_univ _)]
  · rw [BandClock.orthogonal (k.isLt.trans_le h) (k.isLt.trans_le h),if_pos rfl]
    have u : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (k.isLt.trans_le h)).ne'
    rw [Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _ u]
  intro l _ e
  rw [BandClock.orthogonal (l.isLt.trans_le h) (k.isLt.trans_le h),
    if_neg (fun g => e (Fin.ext g)),mul_zero,zero_smul]

theorem realize (h : r ≤ d) (a : ∀ i, 0 < w i) (c : Fin r → ℂ) :
    BandClock.packet d c ∈ LinearMap.range (op (source d w)) := by
  refine ⟨BandClock.packet d (fun i => c i / (w i:ℂ)),?_⟩
  rw [BandClock.packet,map_sum,BandClock.packet]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,eigen h,smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (a i).ne')]

theorem span (h : r ≤ d) (a : ∀ i, 0 < w i) :
    LinearMap.range (op (source d w)) = LinearMap.range (op (band d r)) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [decomposition]
    exact ⟨_,BandClock.realize h _⟩
  rintro _ ⟨v,rfl⟩
  rw [BandClock.linear]
  exact realize h a _

theorem rank (p : 0 < r) (h : r < d) (a : ∀ i, 0 < w i) :
    (source d w).rank = r := by
  change Module.finrank ℂ (LinearMap.range (op (source d w))) = r
  rw [span h.le a]
  exact BandClock.rank p h

end ClockNetwork.CyclicRead
