import JetWardLimitExcitations

/-! # The one-excitation specialization, without fourth-order bounds -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1450000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

abbrev Signals (A : Scheme E) : Net (Fin 3) E := Ordered.out A 1

theorem signals_apply (A : Scheme E) (n : ℕ) (f g h : R) :
    Signals A n ![f,g,h] = (A n).signal f g h := by
  rw [Signals,Ordered.out_apply,Ordered.rest,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem signals_caps (A : Scheme E) :
    Caps (Signals A) ↔ Second A 1 := by
  refine ⟨fun hc f g w hw => ?_,Ordered.out_caps⟩
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp hw
  have he := hc ![f,g,h]
  simp_rw [signals_apply] at he
  exact he

theorem Smeared.signals (hr : Smeared A) : Regular (Signals A) :=
  Ordered.exchange_regular hr _ _

theorem WordCap.signals (hc : WordCap A 3) : Caps (Signals A) :=
  Ordered.out_caps hc.second

theorem WeakHD.excited_full (hw : WeakHD A 3) : FullSpatial (Signals A) :=
  Ordered.exchange_full hw _ _

#print axioms signals_caps
#print axioms WeakHD.excited_full
end ADM.Quantum.JetWard.Regulated
