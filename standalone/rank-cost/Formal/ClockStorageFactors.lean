import Formal.ClockStorageLift

/-!
The six nonlinear factors avoid the dark point in their respective
blocks. Every root in a family can be tested against the same anchor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

open Spectrum
theorem base_lit : Lit 0 0 0 0 := by norm_num [Lit,factor0]

theorem lit0 {t : ℝ} (h : p0 t = 0) : Lit 0 0 0 t := by
  refine ⟨by rw [factor0,h];ring,?_⟩
  intro g
  have e : t = 4/2 := by linarith
  rw [e] at h
  norm_num [p0] at h

theorem seen0 {t : ℝ} (h : p0 t = 0) :
    Seen (t) :=
  ⟨false,false,false,t,0,lit0 h,
    base_lit,(sub_zero _).symm⟩

theorem lit1 {t : ℝ} (h : p1 t = 0) : Lit 0 0 1 t := by
  refine ⟨by rw [factor1,h];ring,?_⟩
  intro g
  have e : t = 4/2 := by linarith
  rw [e] at h
  norm_num [p1] at h

theorem seen1 {t : ℝ} (h : p1 t = 0) :
    Seen (t-r23.value) :=
  ⟨false,false,true,t,r23.value,lit1 h,
    lit1 ((roots1.1 _).mpr (Or.inr (Or.inr (rfl)))),rfl⟩

theorem lit2 {t : ℝ} (h : p2 t = 0) : Lit 0 1 0 t := by
  refine ⟨by rw [factor2,h],?_⟩
  intro g
  have e : t = 5/2 := by linarith
  rw [e] at h
  norm_num [p2] at h

theorem seen2 {t : ℝ} (h : p2 t = 0) :
    Seen (t-r24.value) :=
  ⟨false,true,false,t,r24.value,lit2 h,
    lit2 ((roots2.1 _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))),rfl⟩

theorem lit3 {t : ℝ} (h : p3 t = 0) : Lit 0 1 1 t := by
  refine ⟨by rw [factor3,h],?_⟩
  intro g
  have e : t = 5/2 := by linarith
  rw [e] at h
  norm_num [p3] at h

theorem seen3 {t : ℝ} (h : p3 t = 0) :
    Seen (t-r25.value) :=
  ⟨false,true,true,t,r25.value,lit3 h,
    lit3 ((roots3.1 _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))),rfl⟩

theorem lit4 {t : ℝ} (h : p4 t = 0) : Lit 1 1 0 t := by
  refine ⟨by rw [factor6,h];ring,?_⟩
  intro g
  have e : t = 6/2 := by linarith
  rw [e] at h
  norm_num [p4] at h

theorem seen4 {t : ℝ} (h : p4 t = 0) :
    Seen (t-r26.value) :=
  ⟨true,true,false,t,r26.value,lit4 h,
    lit4 ((roots4.1 _).mpr (Or.inr (Or.inr (Or.inr (rfl))))),rfl⟩

theorem lit5 {t : ℝ} (h : p5 t = 0) : Lit 1 1 1 t := by
  refine ⟨by rw [factor7,h];ring,?_⟩
  intro g
  have e : t = 6/2 := by linarith
  rw [e] at h
  norm_num [p5] at h

theorem seen5 {t : ℝ} (h : p5 t = 0) :
    Seen (t-r27.value) :=
  ⟨true,true,true,t,r27.value,lit5 h,
    lit5 ((roots5.1 _).mpr (Or.inr (Or.inr (rfl)))),rfl⟩

end ClockNetwork.Storage
