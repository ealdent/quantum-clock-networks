import ScalarWardLeg

/-! # A subsequential scalar functional extracted from both Gram legs -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

open Set
abbrev Functional (ι : Type) := Tensor ι →ₗ[ℝ] ℝ

def Limit (T : Net ι E) (l : Filter ℕ) (J : Functional (Both ι)) : Prop :=
  ∀ x, Tendsto (fun n => linear (kernel T) n x) l (𝓝 (J x))

theorem extract (hc : Caps T) (u : Ultrafilter ℕ) :
    ∃ J : Functional (Both ι), Limit T (u : Filter ℕ) J := by
  have bounded (x : Tensor (Both ι)) :
      ∃ z, Tendsto (fun n => linear (kernel T) n x) (u : Filter ℕ) (𝓝 z) := by
    obtain ⟨K,_,hK⟩ := (kernel_caps hc).linear_bound x
    let f := fun n => linear (kernel T) n x
    have h : Icc (-K) K ∈ Ultrafilter.map f u :=
      show f ⁻¹' Icc (-K) K ∈ (u : Filter ℕ) from
        Filter.Eventually.of_forall fun n => abs_le.mp (hK n)
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
    exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩
  choose j hj using bounded
  refine ⟨{toFun := j, map_add' := ?_, map_smul' := ?_},hj⟩
  · intro x y
    apply tendsto_nhds_unique (hj (x+y))
    simpa only [map_add] using (hj x).add (hj y)
  · intro r x
    apply tendsto_nhds_unique (hj (r • x))
    simpa only [map_smul,RingHom.id_apply,smul_eq_mul] using (hj x).const_mul r

variable {l : Filter ℕ} [l.NeBot] {J : Functional (Both ι)}

theorem Limit.moderate (hj : Limit T l J) (hg : Growth T) :
    ∃ m, Moderate m J := by
  obtain ⟨m,hm⟩ := kernel_growth hg
  refine ⟨m,?_⟩
  intro h hh p f
  obtain ⟨a,ha,hb⟩ := hm h hh p f
  refine ⟨a,ha,?_⟩
  intro N k hN
  apply le_of_tendsto (hj (pure (mask p (zoom h N k) * f))).norm
  filter_upwards with n
  rw [linear_pure]
  exact hb N k hN n

theorem Limit.collar (hj : Limit T l J) (hu : l ≤ atTop)
    (hl : Localizes (Sum.inl o : Both ι) (kernel T)) : Collar (Sum.inl o : Both ι) J := by
  intro u f
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((hj (pure (spot (Sum.inl o : Both ι) u*f))).sub
    (hj (pure (mask (collars (Sum.inl o : Both ι)) u*f))))
  simp only [linear_pure]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero] using (hl u f).mono_left hu

theorem Limit.order (hj : Limit T l J) (hu : l ≤ atTop)
    (hl : Localizes (Sum.inl o : Both ι) (kernel T)) (hg : Growth T) :
    ∃ m : ℕ, (slots (Sum.inl o : Both ι)).layer (m+2) ≤ LinearMap.ker J := by
  obtain ⟨m,hm⟩ := hj.moderate hg
  refine ⟨m+2+m,?_⟩
  intro x hx
  rw [LinearMap.mem_ker]
  exact merge hx (m+2) (m+2) (by omega)
    (fun _ he => hm.single (hj.collar hu hl) .sin _ he)
    (fun _ he => hm.single (hj.collar hu hl) .cos _ he)

variable [Fintype ι]

def Invariant (o : ι) (q : R) (J : Functional ι) : Prop :=
  ∀ h x, InPatch q x → J ((slots o).action (fun _ => 0) h x) = 0

theorem Limit.invariant (o : ι) (hj : Limit T l J) (hu : l ≤ atTop)
    (hs : Tracks q T) : Invariant (Sum.inl o : Both ι) q J := by
  intro h x hx
  induction hx with
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]
  | zero => simp
  | smul r _ ih => rw [map_smul,map_smul,ih,smul_zero]
  | tensor f hf =>
    apply tendsto_nhds_unique (hj _)
    simpa only [linear,JetWard.lift_response,kernel_response] using
      (hs h (fst f) (snd f) (fun j => hf (.inl j)) (fun j => hf (.inr j))).mono_left hu

#print axioms extract
#print axioms Limit.order
#print axioms Limit.invariant
end ADM.Quantum.ScalarWard.Depth
