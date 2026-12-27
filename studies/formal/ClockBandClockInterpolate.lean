import Formal.ClockBandClockRange

/-!
Any r distinct matched coordinates admit arbitrary
amplitudes. This is polynomial interpolation at distinct
roots of unity. It rules out a critical circuit of size
r or smaller, even in the ambient two-clock space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}


theorem solve {S : Finset (Fin d)} (u : S.card = r) (w : Fin d → ℂ) :
    ∃ c : Fin r → ℂ, ∀ i ∈ S, packet d c (i,i) = w i := by
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans u)).symm
  let t := fun i => node (f i).val
  have b : Function.Injective t := fun _ _ a =>
    f.injective (Subtype.ext (injective a))
  let V := Matrix.vandermonde t
  have h : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr b
  obtain ⟨c,g⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr h))
    (fun k => w (f k).val)
  refine ⟨c,fun i p => ?_⟩
  have a := congrFun g (f.symm ⟨i,p⟩)
  simp only [V,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,t,Equiv.apply_symm_apply] at a
  simp only [packet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,diagonal]
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans a

theorem interpolate {S : Finset (Fin d)} (h : r ≤ d) (u : S.card ≤ r) (w : Fin d → ℂ) :
    ∃ v, ∀ i ∈ S, op (band d r) v (i,i) = w i := by
  obtain ⟨T,a,_,g⟩ := exists_subsuperset_card_eq (subset_univ S) u
    (by simpa using h)
  obtain ⟨c,t⟩ := solve g w
  exact ⟨(r:ℂ) • packet d c,fun i p => by rw [realize h];exact t i (a p)⟩

theorem empty (e : x.1 ≠ x.2) (u : Site d → ℂ) : op (band d r) u x = 0 := by
  rw [linear]
  simp [packet,atom,e,Finset.sum_apply]

theorem stable {S : Finset (Site d)} (F : Site d → ℝ) (h : r ≤ d) (u : S.card ≤ r) :
    Stable F (band d r) S := by
  intro g v
  obtain ⟨w,t⟩ := interpolate (S:=S.image Prod.fst) h (card_image_le.trans u)
    (fun i => g (F (i,i)) * op (band d r) v (i,i))
  refine ⟨w,?_⟩
  rintro ⟨i,j⟩ p
  by_cases a : i=j
  · subst j
    exact t i (mem_image.mpr ⟨(i,i),p,rfl⟩)
  have b : (i,j).1 ≠ (i,j).2 := a
  simp only [empty b,mul_zero]

end ClockNetwork.BandClock
