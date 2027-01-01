import GowdyWeyl

/-! # Strongly continuous Weyl operators and a dense-family convergence test -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


variable {ι : Type*} {l : Filter ι}

theorem tendsto_from_inner {f : ι → H} {g : H} (hn : ∀ i, ‖f i‖ = ‖g‖)
    (hc : Tendsto (fun i => ⟪g,f i⟫_ℂ) l (𝓝 ⟪g,g⟫_ℂ)) :
    Tendsto f l (𝓝 g) := by
  have he (x : H) (hx : ‖x‖ = ‖g‖) :
      dist x g = Real.sqrt (‖g‖^2-2 * Complex.re ⟪g,x⟫_ℂ+‖g‖^2) := by
    rw [dist_comm,dist_eq_norm,← Real.sqrt_sq (norm_nonneg (g-x)),norm_sub_sq (𝕜 := ℂ),hx]
    rfl
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Tendsto (fun i => Complex.re ⟪g,f i⟫_ℂ) l (𝓝 (Complex.re ⟪g,g⟫_ℂ)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hc
  simp only [fun i => he (f i) (hn i)]
  have h0 := he g rfl
  rw [dist_self] at h0
  rw [h0]
  exact ((tendsto_const_nhds.sub (hh.const_mul 2)).add_const _).sqrt

theorem Total.tendsto {J : Type} {a : J → H} (ha : Total a)
    (V : ι → Unitary) (A : Unitary)
    (ht : ∀ j, Tendsto (fun i => V i (a j)) l (𝓝 (A (a j)))) (f : H) :
    Tendsto (fun i => V i f) l (𝓝 (A f)) := by
  let S := Submodule.span ℂ (Set.range a)
  have hs (x : H) (hx : x ∈ S) : Tendsto (fun i => V i x) l (𝓝 (A x)) := by
    unfold S at hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact ht j
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact tendsto_const_nhds.smul hx
  have hf : f ∈ closure (↑S : Set H) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from ha]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hf (ε/3) hp
  filter_upwards [Metric.tendsto_nhds.mp (hs x hx) (ε/3) hp] with i hi
  apply lt_of_le_of_lt (dist_triangle4 _ (V i x) (A x) _)
  rw [(V i).isometry.dist_eq,A.isometry.dist_eq,dist_comm x]
  linarith

theorem joint {V : ι → Unitary} {A : Unitary} {f : ι → H} {g : H}
    (hv : Tendsto (fun i => V i g) l (𝓝 (A g))) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => V i (f i)) l (𝓝 (A g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h0 := (tendsto_iff_dist_tendsto_zero.mp hf).add (tendsto_iff_dist_tendsto_zero.mp hv)
  rw [zero_add] at h0
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h0
  change dist (V i (f i)) (A g) ≤ dist (f i) g + dist (V i g) (A g)
  exact (dist_triangle _ (V i g) _).trans (by rw [(V i).isometry.dist_eq])

private theorem vacuum_shift {q p : ι → ℝ} {r s : ℝ}
    (hq : Tendsto q l (𝓝 r)) (hp : Tendsto p l (𝓝 s)) :
    Tendsto (fun i => W (q i) (p i) vacuum) l (𝓝 (W r s vacuum)) := by
  apply tendsto_from_inner (by intro i; rw [LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map])
  simp only [W_gram,vacuum_coefficient]
  have ht : Continuous (fun z : ℝ × ℝ => phase ((r*z.2-s*z.1)/2) *
      (Real.exp (-((z.1-r)^2+(z.2-s)^2)/4):ℂ)) := by unfold phase; fun_prop
  simpa only [Function.comp_def] using (ht.tendsto (r,s)).comp (hq.prodMk_nhds hp)

theorem W_tendsto {q p : ι → ℝ} {r s : ℝ}
    (hq : Tendsto q l (𝓝 r)) (hp : Tendsto p l (𝓝 s)) (f : H) :
    Tendsto (fun i => W (q i) (p i) f) l (𝓝 (W r s f)) := by
  refine vacuum_total.tendsto (fun i => W (q i) (p i)) (W r s) ?_ f
  rintro ⟨u,v⟩
  dsimp only [orbit]
  simp only [W_mul]
  have hc : Continuous (fun z : ℝ × ℝ => phase ((z.2*u-z.1*v)/2)) := by
    unfold phase; fun_prop
  exact ((hc.tendsto (r,s)).comp (hq.prodMk_nhds hp)).smul
    (vacuum_shift (hq.add_const u) (hp.add_const v))

#print axioms Total.tendsto
#print axioms W_tendsto
end ADM.Gowdy.Weyl
