import YamabeCarried

/-! Each shift path of the metric lifts to a shift path of its unique
normalized representative. No regularity of a map solving an elliptic
equation on the space of metrics is assumed. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


variable {X : ℝ → Vec R} {Z : ℝ → Q}

theorem Moves.normalize (h : Moves X Z) (hc : Covers X) (hf : Carries X) (hz : Admits (Z 0)) :
    ∃ Y : ℝ → Q, Moves X Y ∧ ∀ t, Admits (Z t) ∧ g (canonical (Z t)) = g (Y t) := by
  obtain ⟨⟨u,hu,he⟩,r,hr⟩ := canonical_spec hz
  obtain ⟨F,h0,hF⟩ := hf u
  have hp (t : ℝ) := hF.positive hc (by rw [h0]; exact hu) t
  let Y := fun t => ShapeTime.conformal (Z t) (pos_pow (hp t) 4)
  have hy : Moves X Y := h.scale hF.fourth (fun t => pos_pow (hp t) 4)
  have eq : g (Y 0) = g (canonical (Z 0)) := by
    apply ShapeTime.g_ext
    rw [he]
    change F 0 ^ 4 • (g (Z 0)).q = _
    rw [h0]
  have hu0 : UnitMetric (Y 0) r :=
    ⟨by rw [eq,hr.volume],by rw [eq,hr.constant],hr.sign⟩
  refine ⟨Y,hy,fun t => ?_⟩
  have hrel : Related (Z t) (Y t) := ⟨F t,hp t,rfl⟩
  have hv := hy.unit hc hu0 t
  exact ⟨hrel.symm.admits hv.admits,canonical_eq hv hrel⟩

theorem Moves.admits (h : Moves X Z) (hc : Covers X) (hf : Carries X) (hz : Admits (Z 0))
    (t : ℝ) : Admits (Z t) := by
  obtain ⟨_,_,h0⟩ := h.normalize hc hf hz
  exact (h0 t).1

theorem Moves.normalized_volume (h : Moves X Z) (hc : Covers X) (hf : Carries X)
    (hz : Admits (Z 0)) (t : ℝ) :
    Variation (fun s => (g (canonical (Z (t+s)))).v)
      (densityRate chart (X t) (g (canonical (Z t))).v) := by
  obtain ⟨Y,hY,hu⟩ := h.normalize hc hf hz
  simp only [show ∀ s, g (canonical (Z s)) = g (Y s) from fun s => (hu s).2]
  exact hY.volume t

theorem sigma_root (z : Q) : ShapeTime.sigma z = Two.root (g z).v := by
  apply eval_ext
  intro x
  rw [Two.root_at (g_positive z)]
  have he := congrArg (eval x) (ShapeTime.sigma_square z)
  rw [map_pow] at he
  rw [← he,Real.sqrt_sq (ShapeTime.sigma_pos z x).le]

theorem Moves.reference (h : Moves X Z) (hc : Covers X) (hf : Carries X)
    (hz : Admits (Z 0)) (t : ℝ) :
    Variation (fun s => reference (Z (t+s))) (Half.rate (1/2) (X t) (reference (Z t))) := by
  simp only [Yamabe.reference,sigma_root]
  have e := ShapeTime.root_rate (F:=fun s => (g (canonical (Z (t+s)))).v) (X t) 1
    (by simpa only [add_zero,Half.rate,one_smul,densityRate] using h.normalized_volume hc hf hz t)
    (g_positive _)
  simpa only [add_zero] using e

#print axioms Moves.normalize
#print axioms Moves.normalized_volume
#print axioms Moves.reference
end ADM.Quantum.Yamabe
