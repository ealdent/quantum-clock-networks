import TorusStripeDrag

/-! # Infinitesimal invariance and invariance along smooth spatial gauge paths -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open EinsteinKinetic (MatJet)
variable {Z : ℝ → Q} {P : ℝ → Tensor R} {X : Vec R}

theorem density_drag (hq : MatJet (fun t => (g (Z t)).q) (lie chart X (g (Z 0)).q))
    (hp : MatJet P (momentumRate chart X (P 0))) :
    JetVariation (fun t => density (Z t) (P t)) (densityRate chart X (density (Z 0) (P 0))) := by
  have hr := ricci_drag hq
  have h₁ := paired hp hr
  have h₂ := paired hp hq
  have h₃ := paired (inverse_drag hq) hr
  rw [momentum_lie] at h₁ h₂
  rw [up_lie] at h₃
  have he := h₁.sub ((JetVariation.const (half R)).mul (h₂.mul h₃))
  unfold density
  convert he using 1
  rw [densityRate,Electric.Chart.dir_sub,Electric.Chart.dir_mul,
    show chart.dir X (half R) = 0 from dir_const _ _,Electric.Chart.dir_mul,densityRate,densityRate]
  ring

/-- Along any metric and true momentum curve with the correct Lie derivatives,
the spatial average is stationary. There is no restriction on the shift. -/
theorem average_drag (hq : MatJet (fun t => (g (Z t)).q) (lie chart X (g (Z 0)).q))
    (hp : MatJet P (momentumRate chart X (P 0))) :
    HasDerivAt (fun t => avg (density (Z t) (P t))) 0 0 := by
  have e := (density_drag hq hp).base.average
  rw [show avg (densityRate chart X (density (Z 0) (P 0))) = 0 from
    each_density chart X integral _] at e
  exact e

theorem reading_drag (u : Atlas s (-4*H))
    (hq : MatJet (fun t => u.q (γ t)) (lie chart X (u.q (γ 0))))
    (hp : MatJet (fun t => (u.W (γ t)).P) (momentumRate chart X (u.W (γ 0)).P)) :
    HasDerivAt (fun t => reading u (γ t)) 0 0 := by
  have e := (average_drag (Z := fun t => u.z (γ t)) hq hp).const_mul H
  simpa only [reading,integrand_eq,map_smul,smul_eq_mul,mul_zero] using e

/-- A connected spatial gauge path in the ambient smooth metric and momentum
variables. The path need not stay inside a TT gauge slice or the chart ball. -/
def SpatialPath (Z : ℝ → Q) (P : ℝ → Tensor R) (X : ℝ → Vec R) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    MatJet (fun r => (g (Z (t+r))).q) (lie chart (X t) (g (Z t)).q) ∧
    MatJet (fun r => P (t+r)) (momentumRate chart (X t) (P t))

private theorem recenter {f : ℝ → ℝ} {t : ℝ} (h : HasDerivAt (fun s => f (t+s)) 0 0) :
    HasDerivAt f 0 t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,add_zero] using h

theorem spatial_constant {a b : ℝ} (h : a ≤ b) {X : ℝ → Vec R}
    (hc : SpatialPath Z P X a b) :
    avg (density (Z a) (P a)) = avg (density (Z b) (P b)) := by
  rcases h.eq_or_lt with rfl | he
  · rfl
  have ht (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun r => avg (density (Z r) (P r))) 0 t := by
    have h' : HasDerivAt (fun r => avg (density (Z (t+r)) (P (t+r)))) 0 0 := by
      apply average_drag (Z := fun r => Z (t+r)) (P := fun r => P (t+r)) (X := X t)
      · rw [add_zero]
        exact (hc t ht).1
      · rw [add_zero]
        exact (hc t ht).2
    exact recenter (f := fun r => avg (density (Z r) (P r))) h'
  obtain ⟨t,_,et⟩ := exists_hasDerivAt_eq_slope (fun r => avg (density (Z r) (P r)))
    (fun _ => 0) he (fun t h => (ht t h).continuousAt.continuousWithinAt)
      (fun t h => ht t (Ioo_subset_Icc_self h))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp et.symm).resolve_right (sub_ne_zero.mpr he.ne'))).symm

/-- Only the metric and its conjugate momentum at the endpoint need agree
with the atlas representative. No scalar or atlas coordinates enter. -/
theorem reading_endpoint (u : Atlas s (-4*H)) {z : Q} {P : Tensor R}
    (hq : (g z).q = u.q d) (hp : P = (u.W d).P) :
    reading u d = H * avg (density z P) := by
  have hb : (g z).b = (g (u.z d)).b := by
    calc
      _ = act (act (g z).b (g (u.z d)).q) (g (u.z d)).b := by
        rw [act_assoc,(g _).reverse,act_delta]
      _ = _ := by
        change act (act (g z).b (u.q d)) _ = _
        rw [← hq,(g _).inverse,delta_act]
  have hG : (g z).G = (g (u.z d)).G := by
    change levi chart (g z).q (g z).b = levi chart (u.q d) (g (u.z d)).b
    rw [hq,hb]
  rw [reading,integrand_eq,map_smul,smul_eq_mul,density,density,hq,hb,hG,hp]
  rfl

#print axioms average_drag
#print axioms spatial_constant
#print axioms reading_endpoint

end ADM.Quantum.TorusAtlas.Stripe
