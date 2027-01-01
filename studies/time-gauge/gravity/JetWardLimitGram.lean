import JetWardLimitLayer

/-! # Compactness of the scalar Gram entries on varying real Hilbert spaces -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1400000

/-- The regulator index is separate from the scale of a localized test. -/
def Capped {E : ℕ → Type*} [∀ n, Norm (E n)] (x : ∀ n, E n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖x n‖ ≤ C

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {ι : Type}

abbrev Net (ι : Type) (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] := (n : ℕ) → Family ι (E n)

def Caps (T : Net ι E) : Prop := ∀ f, Capped (fun n => T n f)

def Growth (T : Net ι E) : Prop :=
  ∃ m : ℕ, ∀ (h : R), Coord h → ∀ (p : ι → Pulse) (f : ι → R), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j : ℕ), 1 ≤ N → ∀ n, ‖T n (mask p (zoom h N j) * f)‖ ≤ C * (N:ℝ)^m

def linear (T : Net ι E) (n : ℕ) : Tensor ι →ₗ[ℝ] E n := PiTensorProduct.lift (T n)

theorem linear_pure (T : Net ι E) (n : ℕ) (f : ι → R) : linear T n (pure f) = T n f :=
  PiTensorProduct.lift.tprod _

variable {T : Net ι E}

theorem Caps.linear_bound (ht : Caps T) (x : Tensor ι) : Capped (fun n => linear T n x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy =>
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    refine ⟨a+b,add_nonneg ha hb,fun n => ?_⟩
    change ‖linear T n (x+y)‖ ≤ _
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  | smul_tprod r f =>
    obtain ⟨a,ha,hx⟩ := ht f
    refine ⟨‖r‖*a,mul_nonneg (norm_nonneg _) ha,fun n => ?_⟩
    change ‖linear T n (r • pure f)‖ ≤ _
    rw [map_smul,linear_pure,norm_smul]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)

/-- The limiting Gram form is constructed below from bounds on the vectors.
No convergent vectors or identifications of their Hilbert spaces are needed. -/
def Gram (T : Net ι E) (l : Filter ℕ) (B : Form ι) : Prop :=
  ∀ x y, Tendsto (fun n => ⟪linear T n x,linear T n y⟫_ℝ) l (𝓝 (B x y))

private theorem scalar_limit (u : Ultrafilter ℕ) {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ n, |f n| ≤ K) : ∃ z, Tendsto f (u : Filter ℕ) (𝓝 z) := by
  have h : Icc (-K) K ∈ Ultrafilter.map f u :=
    show f ⁻¹' Icc (-K) K ∈ (u : Filter ℕ) from
      Filter.Eventually.of_forall fun n => abs_le.mp (hf n)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩

theorem Caps.gram (ht : Caps T) (u : Ultrafilter ℕ) :
    ∃ B : Form ι, Gram T (u : Filter ℕ) B := by
  have bounded (x y : Tensor ι) : ∃ t, Tendsto
      (fun n => ⟪linear T n x,linear T n y⟫_ℝ) (u : Filter ℕ) (𝓝 t) := by
    obtain ⟨a,_,ha⟩ := ht.linear_bound x
    obtain ⟨b,_,hb⟩ := ht.linear_bound y
    exact scalar_limit u (K:=a*b) fun n => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (ha n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (ha n)))
  choose b hb using bounded
  refine ⟨LinearMap.mk₂ ℝ b ?_ ?_ ?_ ?_,hb⟩
  · intro x y z
    apply tendsto_nhds_unique (hb (x+y) z)
    simpa only [map_add,inner_add_left] using (hb x z).add (hb y z)
  · intro r x y
    apply tendsto_nhds_unique (hb (r • x) y)
    simpa only [map_smul,real_inner_smul_left,smul_eq_mul] using (hb x y).const_mul r
  · intro x y z
    apply tendsto_nhds_unique (hb x (y+z))
    simpa only [map_add,inner_add_right] using (hb x y).add (hb x z)
  · intro r x y
    apply tendsto_nhds_unique (hb x (r • y))
    simpa only [map_smul,inner_smul_right,smul_eq_mul] using (hb x y).const_mul r

variable {l : Filter ℕ} {B : Form ι}

theorem Gram.norm_zero (hb : Gram T l B) {x} (hx : B x x = 0) :
    Tendsto (fun n => ‖linear T n x‖) l (𝓝 0) := by
  have e := hb x x
  simp only [real_inner_self_eq_norm_sq,hx] at e
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using e.sqrt

theorem Capped.inner_zero {x y : ∀ n, E n} (h : Capped y)
    (hx : Tendsto (fun n => ‖x n‖) l (𝓝 0)) :
    Tendsto (fun n => ⟪x n,y n⟫_ℝ) l (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)))
    (by simpa only [zero_mul] using hx.mul_const C)

variable [l.NeBot]

theorem Gram.radical (hb : Gram T l B) (ht : Caps T) (x) (hx : B x x = 0) : B x = 0 := by
  apply LinearMap.ext
  intro y
  exact tendsto_nhds_unique (hb x y) ((ht.linear_bound y).inner_zero (hb.norm_zero hx))

theorem Gram.moderate (hb : Gram T l B) (ht : Caps T) (hg : Growth T) :
    ∃ m, ∀ y, Moderate m (B.flip y) := by
  obtain ⟨m,hm⟩ := hg
  refine ⟨m,?_⟩
  intro y h hh p f
  obtain ⟨a,ha,hy⟩ := ht.linear_bound y
  obtain ⟨b,hb',hf⟩ := hm h hh p f
  refine ⟨b*a,mul_nonneg hb' ha,?_⟩
  intro N j hN
  apply le_of_tendsto (hb (pure (mask p (zoom h N j) * f)) y).abs
  filter_upwards with n
  rw [linear_pure,mul_right_comm b]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hf N j hN n) (hy n) (norm_nonneg _) (by positivity))

#print axioms Caps.gram
#print axioms Gram.moderate
end ADM.Quantum.JetWard.Regulated
