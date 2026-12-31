import JetWardLimitSmear

/-! # Exact spatial action can supply the weak smearing hypothesis -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped ContDiff Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1450000

theorem Jets.down {m : ℕ} {δ : ℝ} {g : R} (hg : Jets (m+1) δ g) (i : Fin 3) :
    Jets m δ (chart.d i g) := by
  intro k hk x
  have he : ‖TorusSpace.axis i‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro j
    simp only [TorusSpace.axis]
    split <;> norm_num
  have hn : ‖iteratedFDeriv ℝ k (fderiv ℝ g.val) x‖ ≤ δ := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hg _ (Nat.succ_le_succ hk) x
  apply ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans hn)
  intro v
  let L := iteratedFDeriv ℝ k (fderiv ℝ g.val) x
  have eq : jet k (chart.d i g) x v = L v (TorusSpace.axis i) :=
    iteratedFDeriv_clm_apply_const_apply (c := fderiv ℝ g.val)
      (contDiff_infty_iff_fderiv.mp (smooth g)).2 (WithTop.coe_le_coe.mpr le_top)
  rw [eq]
  exact ((L v).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
    ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (by positivity))))

theorem jets_mul (m : ℕ) (f : R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ g : R, Jets m δ g → Jets m (C*δ) (g*f) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨C,hc,hC⟩ := jet_bound 0 f
    refine ⟨C+1,by positivity,fun δ _ g hg k hk x => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    have hh := hC x
    have hu := hg 0 le_rfl x
    rw [jet,norm_iteratedFDeriv_zero] at hh hu ⊢
    change ‖g.val x * f.val x‖ ≤ _
    rw [norm_mul,mul_comm]
    exact mul_le_mul (hh.trans (le_add_of_nonneg_right zero_le_one)) hu
      (norm_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C,hc,hC⟩ := ih f
    choose D hd hD using fun i => ih (chart.d i f)
    have ht : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (hd i).le
    refine ⟨C+3*((∑ i, D i)+C),by positivity,fun δ hδ g hg k hk x => ?_⟩
    have hlo : Jets m δ g := fun k hk => hg k (hk.trans (Nat.le_succ _))
    rw [add_mul]
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_assoc]
      apply jet_step m _ x (by positivity)
      intro i
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,jet_add,add_mul]
      apply (norm_add_le _ _).trans
      apply add_le_add _ (hC δ hδ _ (hg.down i) m le_rfl x)
      exact (hD i δ hδ _ hlo m le_rfl x).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => (hd j).le) (Finset.mem_univ i)) hδ.le)
    · exact le_add_of_le_of_nonneg (hC δ hδ g hlo k (Nat.le_of_lt_succ hlt) x)
        (by positivity)

theorem Small.fixed {a : R → ℝ} (h : Small a) (u : R) : Small (fun g => a (g*u)) := by
  intro ε he
  obtain ⟨m,δ,hδ,hf⟩ := h ε he
  obtain ⟨C,hc,hC⟩ := jets_mul m u
  refine ⟨m,δ/C,div_pos hδ hc,fun g hg => hf _ ?_⟩
  simpa only [mul_div_cancel₀ _ hc.ne'] using hC _ (div_pos hδ hc) g hg

namespace Stage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Stage E} {D : R → Module.End ℝ E}

/-- No continuity of the constraint operators in the domain norm is assumed. -/
structure SpatialRepresentation (A : Stage E) (D : R → Module.End ℝ E) : Prop where
  action : ∀ u, A.SpatialAction u (D u)
  rows : ∀ x y, Small fun u => ⟪x,D u y⟫_ℝ

theorem recover (f : R) : rho (f*c) s - rho (f*s) c = (1/2:ℝ) • f := by
  rw [rho,rho,d_mul,d_mul,ds,dc]
  have hi : s^2+c^2=1 := circle 0
  calc
    _ = (1/2:ℝ) • (f*(s^2+c^2)) := by
      apply eval_ext
      intro x
      simp only [map_add,map_mul,map_neg,map_sub,map_pow,map_smul,smul_eq_mul]
      ring
    _ = _ := by rw [hi,mul_one]

theorem SpatialRepresentation.smeared (hd : A.SpatialRepresentation D) : A.Smeared := by
  intro x y
  have h (g u : R) : Small (fun f => ⟪x,A.H (rho (f*g) u) y⟫_ℝ) := by
    have he (f : R) : ⟪x,A.H (rho (f*g) u) y⟫_ℝ =
        ⟪x,D (f*g) (A.H u y)⟫_ℝ - ⟪A.H u x,D (f*g) y⟫_ℝ := by
      rw [(hd.action _).mixed,inner_add_right,A.symm,add_sub_cancel_left]
    simp_rw [he]
    exact ((hd.rows _ _).fixed g).sub ((hd.rows _ _).fixed g)
  intro ε hε
  obtain ⟨m,δ,hδ,hf⟩ := (h c s).sub (h s c) _ (half_pos hε)
  refine ⟨m,δ,hδ,fun f hq => ?_⟩
  have hu := hf f hq
  dsimp only at hu ⊢
  rw [← inner_sub_right,← LinearMap.sub_apply,← map_sub,recover,map_smul,
    LinearMap.smul_apply,real_inner_smul_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hu
  linarith

#print axioms recover
#print axioms SpatialRepresentation.smeared
end Stage
end ADM.Quantum.JetWard.Regulated
