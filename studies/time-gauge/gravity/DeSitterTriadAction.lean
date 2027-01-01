import DeSitterTriadPosition

/-! # Action on a fresh site in a prepared word -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Triad
open Product (fill slot)
variable (e : Catalog) (c t : ℝ) (i : ℕ) (b : Side)

theorem transfer_pick (h : ℝ) :
    Weyl.Label.transfer (column e c t i).adj
      (b.pick 0 (h * modulation c (k e i) t 1 0)) =
      b.pick (h * Q c (k e i) t) (h * P c (k e i) t) := by
  rw [column_eq]
  cases b <;> simp [Weyl.Label.transfer,Side.pick,Q,P,Step.top,Step.bot]
  all_goals constructor <;> ring

theorem modulation_word (f : Modes) (hf : f.val i = Position₂.h.val) (h : ℝ) :
    modulationAt e c t i b h (prepare e c t (Product.ket f)) =
      prepare e c t (slot f i (path b (Q c (k e i) t) (P c (k e i) t) h)) := by
  apply (prepare e c t).symm.injective
  rw [modulationAt,inverse_covariant,transfer_pick,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    ← Product.slot_self f i,hf,Physical.Local,Product.site_slot]
  change slot f i (Weyl.W₂ _ Weyl.vacuum₂) = _
  rw [Weyl.W₂_vacuum]
  rfl

theorem times_amp (q p : ℝ) : Complex.I * (-Complex.I * delta q p) = delta q p := by
  rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

theorem fresh (f : Modes) (hf : f.val i = Position₂.h.val) :
    (prepare e c t (Product.ket f),
      amp c (k e i) t • prepare e c t (Product.ket (fill f i b.mode))) ∈
      (position e c t i b).graph := by
  rw [position_iff,smul_smul,amp,times_amp]
  let A := (prepare e c t).toContinuousLinearEquiv.toContinuousLinearMap.comp (slot f i)
  have h := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (strong b (Q c (k e i) t) (P c (k e i) t))
  change HasDerivAt (A ∘ _) (A (_ • b.mode)) 0 at h
  rw [map_smul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  exact modulation_word e c t i b f hf v

theorem scaled (f : Modes) (hf : f.val i = Position₂.h.val) (a : ℂ) :
    (a • prepare e c t (Product.ket f),
      (a * amp c (k e i) t) • prepare e c t (Product.ket (fill f i b.mode))) ∈
      (position e c t i b).graph := by
  rw [mul_smul]
  exact (position e c t i b).graph.smul_mem a (fresh e c t i b f hf)

variable (g : Triad)

/-- Successive graph membership includes all three unbounded-operator
domain conditions at the same time. The initial vector is physical.
The intermediate vectors are in the ambient space. -/
theorem realized (x y z : Side) :
    ∃ v w : Space,
      ((state e c t).val,v) ∈ (position e c t (g.i e) x).graph ∧
      (v,w) ∈ (position e c t (g.j e) y).graph ∧
      (w,g.readings e c t x.mode y.mode z.mode) ∈ (position e c t (g.l e) z).graph := by
  refine ⟨_,_,fresh e c t (g.i e) x (Product.reference Position₂.h) rfl,
    scaled e c t (g.j e) y (g.first e x.mode) (g.first_j e _) (amp c (k e (g.i e)) t),?_⟩
  have ha := scaled e c t (g.l e) z (g.second e x.mode y.mode) (g.second_l e _ _)
    (amp c (k e (g.i e)) t * amp c (k e (g.j e)) t)
  have h (a : Site) : amp c (k e (e.symm a)) t = amp c (siteK a) t := by rw [siteK_at]
  unfold readings amplitude
  rw [← h,← h,← h]
  exact ha

#print axioms transfer_pick
#print axioms modulation_word
#print axioms fresh
#print axioms realized
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
