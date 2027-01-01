import TorusRicciData

/-! # Reciprocal volume derivative and all canonical data on the actual path -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusModuli.Hamilton (motion)
open TorusModuli.Hamilton.Force (matJet_of_smooth sym_jet)
open EinsteinKinetic (MatJet)
variable {b : Gauge u} {γ : ℝ → State} {t : ℝ}

private theorem volume_derivative {z : ℝ → Q} {A : Tensor R}
    (hs : ∀ i j x, ContDiffAt ℝ ∞
      (fun y : ℝ × Point => eval y.2 ((g (z y.1)).q i j)) (t,x))
    (hd : ∀ i j x, HasDerivAt (fun r => eval x ((g (z r)).q i j)) (eval x (A i j)) t)
    (x : Point) :
    HasDerivAt (fun r => eval x (g (z r)).w)
      (-(eval x (g (z t)).w / 2 * (atPoint (g (z t)).b x * atPoint A x).trace)) t := by
  let y := fun r => z (t+r)
  have hq : MatJet (fun r => (g (y r)).q) A := by
    refine matJet_of_smooth ?_ ?_
    · intro i j x
      let l := fun r : ℝ × Point => (t+r.1,r.2)
      have hh : ContDiffAt ℝ ∞ (fun r : ℝ × Point => eval r.2 ((g (z r.1)).q i j)) (l (0,x)) := by
        simpa only [l,add_zero] using hs i j x
      exact hh.comp _ (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)
    · intro i j x
      have h : HasDerivAt (fun r => eval x ((g (z r)).q i j)) (eval x (A i j)) (t+0) := by
        simpa using hd i j x
      simpa only [Function.comp_def,mul_one] using h.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  have ha := sym_jet (fun r => (g (y r)).sq) hq
  have hw := (TorusModuli.Hamilton.Force.inverse_jet (u := y) hq).base.pointwise x
  rw [velocity_w,project_pack _ ha,unpack_pack,Symbol.dw_eq,map_neg,map_mul,map_mul,
    at_pair _ ha,show eval x (half R) = 1/2 from rfl] at hw
  simp only [y,add_zero,show ∀ v : ℝ, 1/2*v = v/2 from fun _ => by ring] at hw
  have hw' := hw
  rw [← sub_self t] at hw'
  simpa only [Function.comp_def,add_sub_cancel,mul_one,sub_self] using
    hw'.comp (h := fun r => r-t) t ((hasDerivAt_id' t).sub_const t)

theorem density_step (h : ADMAt b γ t) (hp : Pure (γ t)) (x : Point) :
    let m := data b γ x
    HasDerivAt m.w (-(m.N t * m.expansion t * m.w t)) t := by
  let m := data b γ x
  let A := motion (u.z (γ t)) (b.N (γ t)) (b.shift (γ t)) (u.W (γ t)).P
  have hw := volume_derivative (z := fun y => u.z (γ y)) (A := A) h.regular.metric h.metric x
  have hq : atPoint A x = (2*m.N t) • m.lowered t := by
    ext i j
    exact (h.metric i j x).unique ((metric_step h hp x) i j)
  have hi : m.b t * m.q t = 1 := at_inverse _ _
  change HasDerivAt m.w (-(m.w t / 2 * (m.b t * atPoint A x).trace)) t at hw
  rw [hq,Slice.lowered,Matrix.mul_smul,← Matrix.mul_assoc,hi,one_mul,
    Matrix.trace_smul,smul_eq_mul] at hw
  change HasDerivAt m.w (-(m.N t * m.expansion t * m.w t)) t
  rw [Slice.expansion,show m.N t * (m.K t).trace * m.w t =
    m.w t / 2 * (2*m.N t * (m.K t).trace) by ring]
  exact hw

theorem canonical (h : ADMAt b γ t) (hp : Pure (γ t)) (x : Point) :
    (data b γ x).Canonical (3*c^2/16) t := by
  refine ⟨at_sym (g (u.z (γ t))).sq x,at_sym (u.W (γ t)).sym x,at_inverse _ _,at_reverse _ _,
    ?_,right_ne_zero_of_mul (h.oriented x).ne,?_,energy_eq h hp x,
    metric_step h hp x,momentum_step h hp x,density_step h hp x⟩
  · simpa only [map_mul,map_one] using congrArg (eval x) (g (u.z (γ t))).volume
  · have hc : ContDiffAt ℝ ∞ (fun r : ℝ => eval x (b.N (γ r))) t :=
      (h.regular.lapse x).comp t (f := fun r : ℝ => (r,x))
        (contDiffAt_id.prodMk contDiffAt_const)
    exact hc.differentiableAt (by simp)

theorem on_path {ε : ℝ} (h : Trajectory u d ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    ∀ᶠ r in 𝓝 t, (data b γ x).Canonical (3*c^2/16) r :=
  (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono
    fun _ hr => canonical (h.adm b hr) (h.pure _ hr) x

#print axioms density_step
#print axioms canonical
#print axioms on_path
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
