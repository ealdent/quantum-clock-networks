import ClockFlow.Lag

/-! Shift the same lag relation throughout a finite experiment.
Include its reverse so projection commutes with reflection. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

namespace Lag
variable (A : Lag C l k)

def forward (j : ℕ) :=
  C.orbit A.y (j+k)-coeff q l k • C.mirror.v A.z j-
    coeff q l (l-k) • C.mirror.v A.z (j+l)

def back (j : ℕ) :=
  C.orbit A.y (j+(l-k))-coeff q l k • C.mirror.v A.z (j+l)-
    coeff q l (l-k) • C.mirror.v A.z j

theorem reverse {n j : ℕ} (p : j+l ≤ 2*n) :
    C.mirror.R n (A.forward j) = A.back (2*n-(j+l)) := by
  have a := A.room
  rw [forward,back,map_sub,map_sub,map_smul,map_smul,C.reverse _ _ _ (by omega),
    C.mirror.flip _ _ _ (by omega),C.mirror.flip _ _ _ p,
    show 2*n-(j+l)+(l-k) = 2*n-(j+k) by omega,show 2*n-(j+l)+l = 2*n-j by omega]

def family : Family (Double Y) Y q where
  toMirror := C.mirror
  extra m := {z | ∃ j, j+l ≤ m+1 ∧ (A.forward j = z ∨ A.back j = z)}
  growExtra := by
    intro m n h z hz
    obtain ⟨j,u,w⟩ := hz
    exact ⟨j,by omega,w⟩
  rev := by
    rintro m n d z ⟨j,u,g⟩
    refine ⟨2*n-(j+l),by omega,?_⟩
    rcases g with rfl|rfl
    · exact Or.inr (A.reverse (by omega)).symm
    left
    have e := A.reverse (n := n) (j := 2*n-(j+l)) (by omega)
    rw [show 2*n-(2*n-(j+l)+l) = j by omega] at e
    rw [← e,C.mirror.twice]

theorem stable (i : Y) : A.family.stable i := by
  intro n
  exact (C.stable i n).trans (C.stable i 0).symm

theorem valid : A.family.valid C.port := by
  rintro m n d z ⟨j,u,g⟩
  have a := A.room
  have e (r : ℕ) (h : r ≤ 2*n) :
      C.port.reduce n (C.mirror.reflect n (C.mirror.v A.z r)) =
        -Mirror.weight q n r • C.B n (H.P A.y) := by
    rw [← A.match0]
    exact A.family.reads C.port A.z n r h
  change C.port.reduce n (C.mirror.reflect n z) = 0
  have sep := A.apart n
  rcases g with rfl|rfl
  · simp only [forward,map_sub,map_smul,e j (by omega),e (j+l) (by omega),
      C.available A.y n (j+k) (by omega) k (by omega) (by omega) sep,
      A.toWindow.cancel (j := j) (n := n) (by omega)]
    module
  simp only [back,map_sub,map_smul,e j (by omega),e (j+l) (by omega),
    C.available A.y n (j+(l-k)) (by omega) k (by omega) (by omega) sep,
    A.toWindow.cancel_rev (j := j) (n := n) (by omega)]
  module

end Lag
end ClockFlow.Persistent
