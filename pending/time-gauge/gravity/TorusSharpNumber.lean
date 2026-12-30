import TorusSharpHusimiExact

/-! # The common sharp domain is precisely the finite occupation form domain -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral law momentum)
open AntiWick.Infinite.Occupation (fock_mass)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

/-- The contribution from one occupation to the mean number in a marked shear.
The sum is interpreted only under summability or the equivalent graph condition. -/
def countWeight (i : Fin 5) (x : ↥neutral) (μ : AllOcc) : ℝ :=
  (μ.count (mode i):ℝ) * ‖x.val μ‖^2

variable {h : ℝ} {i : Fin 5} {x q p : ↥neutral}

namespace Count

private def create (i : Fin 5) (x : ↥neutral) (μ : AllOcc) :=
  amp (μ.count (mode i)) * x.val (μ.erase (mode i))

private def destroy (i : Fin 5) (x : ↥neutral) (μ : AllOcc) :=
  amp (μ.count (mode i) + 1) * x.val (mode i ::ₘ μ)

private theorem cons_inj (i : Fin 5) :
    Function.Injective (fun μ : AllOcc => mode i ::ₘ μ) :=
  fun _ _ => (Multiset.cons_inj_right _).mp

private theorem cons_miss {μ : AllOcc}
    (hm : μ ∉ Set.range (fun ν : AllOcc => mode i ::ₘ ν)) : mode i ∉ μ :=
  fun hn => hm ⟨_,Multiset.cons_erase hn⟩

private theorem create_sum {r : ℝ} :
    HasSum (fun μ => ‖create i x μ‖^2) r ↔
      HasSum (fun μ => ‖x.val μ‖^2 + countWeight i x μ) r := by
  have hz (μ : AllOcc) (hm : μ ∉ Set.range (fun ν : AllOcc => mode i ::ₘ ν)) :
      ‖create i x μ‖^2 = 0 := by simp [create,Multiset.count_eq_zero_of_notMem (cons_miss hm)]
  rw [← (cons_inj i).hasSum_iff hz]
  have he (μ : AllOcc) : ‖create i x (mode i ::ₘ μ)‖^2 = ‖x.val μ‖^2 + countWeight i x μ := by
    rw [create,Multiset.count_cons_self,Multiset.erase_cons_head,norm_mul,mul_pow,amp,
        Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_add,Nat.cast_one,countWeight,add_mul,one_mul,add_comm]
  simp only [Function.comp_def,he]

private theorem destroy_sum {r : ℝ} (hc : HasSum (countWeight i x) r) :
    HasSum (fun μ => ‖destroy i x μ‖^2) r := by
  have hz (μ : AllOcc) (hm : μ ∉ Set.range (fun ν : AllOcc => mode i ::ₘ ν)) :
      countWeight i x μ = 0 := by simp [countWeight,Multiset.count_eq_zero_of_notMem (cons_miss hm)]
  refine ((cons_inj i).hasSum_iff hz |>.mpr hc).congr_fun fun μ => ?_
  simp only [Function.comp_apply,destroy,countWeight,Multiset.count_cons_self,norm_mul,
    mul_pow,amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Summability at this slot alone gives both neutral ladder vectors. -/
private theorem ladders (hc : Summable (countWeight i x)) :
    ∃ y z : ↥neutral,
      (∀ μ : AllOcc, y.val μ = destroy i x μ) ∧
      (∀ μ : AllOcc, z.val μ = create i x μ) := by
  have hl := destroy_sum hc.hasSum
  have hr := create_sum.mpr ((fock_mass x.val).add hc.hasSum)
  let y : Space := ⟨destroy i x,memℓp_gen (by simpa using hl.summable)⟩
  let z : Space := ⟨create i x,memℓp_gen (by simpa using hr.summable)⟩
  have hy : y ∈ neutral := by
    intro μ hm
    change destroy i x μ = 0
    rw [destroy,x.property (mode i ::ₘ μ) (by rwa [momentum_mode]),mul_zero]
  have hz : z ∈ neutral := by
    intro μ hm
    change create i x μ = 0
    by_cases hi : mode i ∈ μ
    · have hd : momentum (μ.erase (mode i)) ≠ 0 := by
        rwa [← momentum_mode i,Multiset.cons_erase hi]
      rw [create,x.property _ hd,mul_zero]
    simp [create,Multiset.count_eq_zero_of_notMem hi]
  exact ⟨⟨y,hy⟩,⟨z,hz⟩,fun _ => rfl,fun _ => rfl⟩

private theorem ket_entry (μ : Occ) (v : ↥neutral) :
    ⟪j (e μ),v⟫_ℂ = v.val μ.val := by
  rw [j_e]
  exact AntiWick.basis_left μ.val v.val

private theorem simultaneous (hc : Summable (countWeight i x)) (h : ℝ) :
    ∃ q p : ↥neutral, (x,q) ∈ graph (Q i) ∧ (x,p) ∈ graph (P h i) := by
  obtain ⟨y,z,hy,hz⟩ := ladders hc
  have ht := finitePart_lower (x:=x) (y:=y) i (fun μ => by
    rw [raise_e,map_smul,inner_smul_left,conj_amp,ket_entry,ket_entry,hy]; rfl)
  have hu := finitePart_raise (x:=x) (y:=z) i (fun μ => by
    rw [lower_e,map_smul,inner_smul_left,conj_amp,ket_entry,ket_entry,hz]; rfl)
  have hq : Tendsto (fun s => j (Q i (finitePart x s))) atTop (𝓝 ((1/2:ℂ) • (y+z))) := by
    simpa only [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add] using
      (ht.add hu).const_smul (1/2:ℂ)
  have hp : Tendsto (fun s => j (P h i (finitePart x s))) atTop
      (𝓝 ((-Complex.I * (h:ℂ)) • (y-z))) := by
    simpa only [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub] using
      (ht.sub hu).const_smul (-Complex.I * (h:ℂ))
  exact ⟨_,_,(graph_closed _).mem_of_tendsto ((finitePart_limit x).prodMk_nhds hq)
    (Eventually.of_forall fun _ => graph_mem _ _),
    (graph_closed _).mem_of_tendsto ((finitePart_limit x).prodMk_nhds hp)
    (Eventually.of_forall fun _ => graph_mem _ _)⟩

end Count

/-- The complete sum, established from the two graph memberships before
evaluating any real-valued infinite sum. -/
theorem count_hasSum (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i)) (hp : (x,p) ∈ graph (P h i)) :
    HasSum (countWeight i x) (‖Husimi.creator h q p‖^2 - ‖x‖^2) := by
  have he : HasSum (fun μ => ‖Count.create i x μ‖^2) (‖Husimi.creator h q p‖^2) := by
    refine (fock_mass (Husimi.creator h q p).val).congr_fun fun μ => ?_
    rw [Husimi.creator_coeff hh hq hp]
    rfl
  have h₀ := (Count.create_sum.mp he).sub (fock_mass x.val)
  simpa only [Pi.sub_apply,add_sub_cancel_left,Submodule.norm_coe] using h₀

theorem count_of_graph (hh : 0 < h) (hq : (x,q) ∈ graph (Q i)) (hp : (x,p) ∈ graph (P h i)) :
    Summable (countWeight i x) :=
  (count_hasSum hh.ne' hq hp).summable

theorem count_iff_graph (hh : 0 < h) :
    Summable (countWeight i x) ↔ ∃ q p : ↥neutral, (x,q) ∈ graph (Q i) ∧ (x,p) ∈ graph (P h i) :=
  ⟨fun hc => Count.simultaneous hc h,fun ⟨_,_,hq,hp⟩ => count_of_graph hh hq hp⟩

theorem graph_of_count (hh : 0 < h) (hc : Summable (countWeight i x)) :
    ∃ q p : ↥neutral, (x,q) ∈ graph (Q i) ∧ (x,p) ∈ graph (P h i) :=
  (count_iff_graph hh).mp hc

/-- The added unit in the Husimi moment is the creation correction on a
normalized state. No assumptions on other sites or modes enter the formula. -/
theorem husimi_count (hh : 0 < h) (hx : ‖x‖ = 1) (hc : Summable (countWeight i x)) :
    Integrable (husimiError i h 0 x) (law AllMode) ∧
    (∫ z, husimiError i h 0 x z ∂law AllMode) = h * ((∑' μ, countWeight i x μ) + 1) := by
  obtain ⟨q,p,hq,hp⟩ := graph_of_count hh hc
  obtain ⟨hi,he⟩ := Husimi.integrated hh.ne' hq hp 0
  rw [map_zero,zero_smul,sub_zero,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hh.le] at he
  rw [(count_hasSum hh.ne' hq hp).tsum_eq,hx,one_pow,sub_add_cancel]
  exact ⟨hi,he⟩

#print axioms count_hasSum
#print axioms count_of_graph
#print axioms graph_of_count
#print axioms count_iff_graph
#print axioms husimi_count
end ADM.Quantum.Sharp.Free
