import JetWardLimitGram

/-! # A regulator-independent Ward test, without a common limit space -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1400000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {ι : Type} {T : Net ι E}

/-- Only localization of a single profile adjacent to the root is used. -/
def Localizes [DecidableEq ι] (o : ι) (T : Net ι E) : Prop :=
  ∀ u f, Tendsto (fun n => ‖T n (spot o u*f) - T n (mask (collars o) u*f)‖) atTop (𝓝 0)

/-- The spatial tests only compare words of the same arity. -/
def Spatial [DecidableEq ι] [Fintype ι] (T : Net ι E) : Prop :=
  ∀ h, Trig h ∨ Fintype.card ι = 2 → ∀ f g,
    Tendsto (fun n => ⟪response (fun _ => 1/2) h (T n) f,T n g⟫_ℝ +
      ⟪T n f,response (fun _ => 1/2) h (T n) g⟫_ℝ) atTop (𝓝 0)

variable {l : Filter ℕ} [l.NeBot] {B : Form ι}

theorem Gram.collar [DecidableEq ι] {o : ι} (hb : Gram T l B) (hl : l ≤ atTop)
    (ht : Caps T) (hc : Localizes o T) (y) : Collar o (B.flip y) := by
  intro u f
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((hb (pure (spot o u*f)) y).sub (hb (pure (mask (collars o) u*f)) y))
  simp only [linear_pure,← inner_sub_left]
  exact (ht.linear_bound y).inner_zero ((hc u f).mono_left hl)

theorem Gram.ward [DecidableEq ι] [Fintype ι] (o : ι)
    (hb : Gram T l B) (hl : l ≤ atTop) (ht : Caps T) (hs : Spatial T) : Ward o B := by
  refine ⟨?_,hb.radical ht,?_⟩
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (hb x y) (hb y x)
      (Filter.Eventually.of_forall fun _ => real_inner_comm _ _)
  intro h hh x y
  induction x using PiTensorProduct.induction_on with
  | add _ _ hx hy =>
    simp only [map_add,LinearMap.add_apply]
    linarith
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | add _ _ hx hy =>
      simp only [map_add]
      linarith
    | smul_tprod t g =>
      let A := (slots o).action (fun _ => 1/2) h
      have hz : B (A (pure f)) (pure g) + B (pure f) (A (pure g)) = 0 := by
        apply tendsto_nhds_unique ((hb _ _).add (hb _ _))
        simp only [A,linear_pure]
        simpa only [linear,JetWard.lift_response] using (hs h hh f g).mono_left hl
      change B (A (r • pure f)) (t • pure g) + B (r • pure f) (A (t • pure g)) = _
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      linear_combination r*t*hz

theorem Gram.alternating {T : Net (Fin 2) E} {B : Form (Fin 2)}
    (hb : Gram T l B) (ha : ∀ n f g, T n ![f,g] = -T n ![g,f]) (f g : R) :
    B (pure ![f,g]) = -B (pure ![g,f]) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.neg_apply]
  apply tendsto_nhds_unique_of_eventuallyEq (hb _ _) (hb _ _).neg
  filter_upwards with n
  rw [linear_pure,linear_pure,ha,inner_neg_left]

theorem tree [DecidableEq ι] [Fintype ι] (o : ι) (hι : 3 ≤ Fintype.card ι)
    (ht : Caps T) (hg : Growth T) (hc : Localizes o T) (hs : Spatial T) (f : ι → R) :
    Tendsto (fun n => ‖T n f‖) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨B,hb⟩ := ht.gram u
  obtain ⟨m,hm⟩ := hb.moderate ht hg
  have hz := (hb.ward o hu ht hs).higher hι (localized_layer (hb.collar hu ht hc) hm)
  have hn := hb.norm_zero (x:=pure f) (by rw [hz]; rfl)
  simpa only [linear_pure] using hn

theorem pair {T : Net (Fin 2) E} (ht : Caps T) (hg : Growth T)
    (hc : Localizes 0 T) (hs : Spatial T)
    (ha : ∀ n f g, T n ![f,g] = -T n ![g,f]) (f g : R) :
    Tendsto (fun n => ‖T n ![f,g]‖) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨B,hb⟩ := ht.gram u
  obtain ⟨m,hm⟩ := hb.moderate ht hg
  have hz := (hb.ward 0 hu ht hs).pair (localized_layer (hb.collar hu ht hc) hm)
    (hb.alternating ha) f g
  have hn := hb.norm_zero (x:=pure ![f,g]) (by rw [hz]; rfl)
  simpa only [linear_pure] using hn

#print axioms Gram.ward
#print axioms tree
#print axioms pair
end ADM.Quantum.JetWard.Regulated
