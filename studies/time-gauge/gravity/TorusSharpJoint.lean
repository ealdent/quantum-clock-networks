import TorusSharpJointCore

/-! # The weak canonical relation needs no product domains -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {h : ℝ} {i k : Fin 5} {x y q p : ↥neutral}

private theorem adj_graph_core {A : Op D} (hA : NormalField.Sym j A)
    (hx : (x,q) ∈ graph A) (z : D) : ⟪q,j z⟫_ℂ = ⟪x,j (A z)⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg conj (graph_weak hA hx z).symm

/-- To transfer a commutator identity only one vector must be approximated
in both graph norms. No product of two closed operators is evaluated. -/
theorem weak_of_joint_core {A B : Op D} {c : ℂ} {u v : ↥neutral}
    (hA : NormalField.Sym j A) (hB : NormalField.Sym j B)
    (hcomm : A * B - B * A = c • (1 : Op D))
    (hx : (x,p) ∈ graph A) (hx' : (x,q) ∈ graph B)
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → D}
    (ht : Tendsto (fun n => j (f n)) l (𝓝 y))
    (hu : Tendsto (fun n => j (A (f n))) l (𝓝 u))
    (hv : Tendsto (fun n => j (B (f n))) l (𝓝 v)) :
    ⟪p,v⟫_ℂ - ⟪q,u⟫_ℂ = c * ⟪x,y⟫_ℂ := by
  have hl := ((tendsto_const_nhds (x := p)).inner (𝕜:=ℂ) hv).sub
    ((tendsto_const_nhds (x := q)).inner (𝕜:=ℂ) hu)
  have hr := ((tendsto_const_nhds (x := x)).inner (𝕜:=ℂ) ht).const_mul c
  refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
  have he : A (B (f n)) - B (A (f n)) = c • f n :=
    LinearMap.congr_fun hcomm (f n)
  rw [adj_graph_core hA hx,adj_graph_core hB hx',← inner_sub_right,← map_sub,he,
    map_smul,inner_smul_right]

theorem commutator_delta (h : ℝ) (i k : Fin 5) :
    P h i * Q k - Q k * P h i =
      (if i = k then -Complex.I * (h : ℂ) else 0) • (1 : Op D) := by
  rw [commutator]
  split <;> simp

/-- The exact canonical identity at one shear on the intersection of
the two closed domains, with no product-domain hypotheses. -/
theorem graph_canonical (hh : h ≠ 0) {Xq Xp Yq Yp : ↥neutral}
    (hxq : (x,Xq) ∈ graph (Q i)) (hxp : (x,Xp) ∈ graph (P h i))
    (hyq : (y,Yq) ∈ graph (Q i)) (hyp : (y,Yp) ∈ graph (P h i)) :
    ⟪Xp,Yq⟫_ℂ - ⟪Xq,Yp⟫_ℂ = -Complex.I * (h : ℂ) * ⟪x,y⟫_ℂ := by
  obtain ⟨hq,hp⟩ := finitePart_pair hh hyq hyp
  have he := weak_of_joint_core (P_sym h i) (Q_sym i) (commutator_delta h i i)
    hxp hxq (finitePart_limit y) hp hq
  simpa only [if_pos rfl] using he

/-- Every canonical form relation holds at once on the common graph
domain of the ten shears. -/
theorem graph_relations (hh : h ≠ 0) {Xq Xp Yq Yp : Fin 5 → ↥neutral}
    (hxq : ∀ i, (x,Xq i) ∈ graph (Q i)) (hxp : ∀ i, (x,Xp i) ∈ graph (P h i))
    (hyq : ∀ i, (y,Yq i) ∈ graph (Q i)) (hyp : ∀ i, (y,Yp i) ∈ graph (P h i))
    (i k : Fin 5) :
    ⟪Xp i,Yq k⟫_ℂ - ⟪Xq k,Yp i⟫_ℂ =
      (if i = k then -Complex.I * (h:ℂ) else 0) * ⟪x,y⟫_ℂ ∧
    ⟪Xq i,Yq k⟫_ℂ = ⟪Xq k,Yq i⟫_ℂ ∧ ⟪Xp i,Yp k⟫_ℂ = ⟪Xp k,Yp i⟫_ℂ := by
  obtain ⟨hqi,hpi⟩ := finitePart_pair hh (hyq i) (hyp i)
  obtain ⟨hqk,hpk⟩ := finitePart_pair hh (hyq k) (hyp k)
  refine ⟨weak_of_joint_core (P_sym h i) (Q_sym k) (commutator_delta h i k)
    (hxp i) (hxq k) (finitePart_limit y) hpi hqk,?_,?_⟩
  · have e := weak_of_joint_core (c := 0) (Q_sym i) (Q_sym k)
      ((sub_eq_zero.mpr (Q_comm i k)).trans (zero_smul ℂ (1 : Op D)).symm)
      (hxq i) (hxq k) (finitePart_limit y) hqi hqk
    simpa only [zero_mul,sub_eq_zero] using e
  · have e := weak_of_joint_core (c := 0) (P_sym h i) (P_sym h k)
      ((sub_eq_zero.mpr (P_comm h i k)).trans (zero_smul ℂ (1 : Op D)).symm)
      (hxp i) (hxp k) (finitePart_limit y) hpi hpk
    simpa only [zero_mul,sub_eq_zero] using e

#print axioms weak_of_joint_core
#print axioms graph_canonical
#print axioms graph_relations

end ADM.Quantum.Sharp.Free
