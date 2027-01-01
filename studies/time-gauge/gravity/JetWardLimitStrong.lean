import JetWardLimitSignal

/-! # A strong one-excitation test using exactly one disjoint matrix sector -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1550000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

/-- A single disjoint test of type (3,1) plus responding, bounded
one-excitation commutators suffice for their norm to tend to zero. -/
theorem signal_limit (hw : WeakAt A 3 1) (hr : Smeared A)
    (hc : Caps (Signals A)) (hs : FullSpatial (Signals A)) (f g h : R) :
    Fades fun n => (A n).signal f g h :=
  Ordered.strong (k:=1) hw.off ((signals_caps A).mp hc) hr.signals.lower hs f g [h] rfl

theorem WeakHD.strong (hd : WeakHD A 3) (hw : WeakAt A 3 1) (hr : Smeared A)
    (hc : Caps (Signals A)) (f g h : R) :
    Fades fun n => (A n).signal f g h :=
  signal_limit hw hr hc hd.excited_full f g h

theorem Represented.signal (hr : Represented A) (hw : WeakAt A 3 1)
    (hc : Caps (Signals A)) (f g h : R) :
    Fades fun n => (A n).signal f g h :=
  (hr.covariant.weak 3).strong hw hr.smeared hc f g h

#print axioms signal_limit
#print axioms WeakHD.strong
#print axioms Represented.signal
end ADM.Quantum.JetWard.Regulated
