import TorusCanonicalPatchCode

/-! # Stable clock decoding from an arbitrarily small five-point patch -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Set
open scoped Real
open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal.Smear (Profile)
open Measurement (epoch)
variable {δ q s c a radius ε : ℝ} {p : Profile δ} {b : Slot}
set_option maxHeartbeats 800000

/-- Fit the five measured values directly. Any chosen minimizer on the compact
window obeys the same bound, including for inputs off the ideal curve. -/
theorem Scan.patch_nearest (S : Scan p b) (s : ℝ) (hc : c ≠ 0) (ha : 0 ≤ a)
    (hq : 0 < q) (hq' : q < π) :
    ∃ D : (Fin 5 → ℝ) → Reading a, ∀ t : Reading a, ∀ v : Fin 5 → ℝ, ∀ d : ℝ,
      (∀ i, |v i - S.patchCode q s c t i| ≤ d) →
      |t.val - (D v).val| ≤ (2 * S.patchRate q s c a) * d := by
  have hm (v : Fin 5 → ℝ) : ∃ r : Reading a, ∀ t : Reading a,
      dist (S.patchCode q s c r) v ≤ dist (S.patchCode q s c t) v := by
    obtain ⟨r,hr,hmin⟩ := (isCompact_Icc (a:=-a) (b:=a)).exists_isMinOn
      ⟨0,neg_nonpos.mpr ha,ha⟩
      (((S.patchCode_continuous q s c).dist (continuous_const (y:=v))).continuousOn)
    exact ⟨⟨r,abs_le.mpr hr⟩,fun t => hmin (abs_le.mp t.property)⟩
  obtain ⟨D,hD⟩ := Classical.axiomOfChoice hm
  refine ⟨D,fun t v d hd => ?_⟩
  have h₁ : dist (S.patchCode q s c t) v ≤ d := by
    rw [dist_comm,dist_eq_norm,pi_norm_le_iff_of_nonempty]
    exact fun i => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hd i
  have h₂ := (hD v t).trans h₁
  have hdist : dist (S.patchCode q s c t) (S.patchCode q s c (D v)) ≤ d+d :=
    (dist_triangle _ v _).trans (add_le_add h₁ (by rwa [dist_comm]))
  refine (S.patch_inverse s hc hq hq' t (D v)).trans
    ((mul_le_mul_of_nonneg_left hdist (S.patchRate_pos s a hc hq hq').le).trans_eq ?_)
  ring

/-- The five positions, common coupling and decoder are chosen before the
observation. The cap holds at every real phase, independent of the window. -/
theorem patch_bound (p : Profile δ) (b : Slot) (s : ℝ) (hc : c ≠ 0)
    (ha : 0 ≤ a) (hr : 0 < radius) :
    ∃ (S : Scan p b) (y : Fin 5 → X) (κ : ℝ) (D : (Fin 5 → ℝ) → Reading a) (C : ℝ),
      0 < κ ∧ (∀ i, ‖y i‖ < radius) ∧ 0 < C ∧
      (∀ τ i, |κ * S.mean (y i) τ| ≤ π/4) ∧
      ∀ t : Reading a, ∀ v : Fin 5 → ℝ, ∀ d : ℝ,
        (∀ i, |v i - Real.sin (κ * S.mean (y i) (epoch s c t))| ≤ d) →
        |t.val - (D v).val| ≤ C * d := by
  obtain ⟨S,m,hm⟩ := scan_at p b
  let q := min radius π / 2
  have hq : 0 < q := half_pos (lt_min hr Real.pi_pos)
  have hlt : q < min radius π := half_lt_self (lt_min hr Real.pi_pos)
  have hπ := hlt.trans_le (min_le_right _ _)
  obtain ⟨D,hD⟩ := S.patch_nearest s hc ha hq hπ
  exact ⟨S,S.patch q,S.patchScale,D,2 * S.patchRate q s c a,S.patchScale_pos,
    S.patch_small hm hq (hlt.trans_le (min_le_left _ _)),
    mul_pos two_pos (S.patchRate_pos s a hc hq hπ),S.patch_cap q,hD⟩

theorem patch_decoder (p : Profile δ) (b : Slot) (s : ℝ) (hc : c ≠ 0)
    (ha : 0 ≤ a) (hr : 0 < radius) :
    ∃ (S : Scan p b) (y : Fin 5 → X) (κ : ℝ) (D : (Fin 5 → ℝ) → Reading a),
      0 < κ ∧ (∀ i, ‖y i‖ < radius) ∧
      ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : Reading a, ∀ v : Fin 5 → ℝ,
        (∀ i, |v i - Real.sin (κ * S.mean (y i) (epoch s c t))| < d) →
        |t.val - (D v).val| < ε := by
  obtain ⟨S,y,κ,D,C,hκ,hy,hC,_,h⟩ := patch_bound p b s hc ha hr
  refine ⟨S,y,κ,D,hκ,hy,fun ε he => ⟨(ε/2)/C,div_pos (half_pos he) hC,
    fun t v hv => ?_⟩⟩
  refine (h t v _ (fun i => (hv i).le)).trans_lt ?_
  rw [mul_div_cancel₀ _ hC.ne']
  exact half_lt_self he

#print axioms Scan.patch_nearest
#print axioms patch_bound
#print axioms patch_decoder
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
