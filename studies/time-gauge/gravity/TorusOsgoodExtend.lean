import TorusOsgoodJetModes
import TorusOsgoodLift

/-! # Low tests retain the same ordered Hessian cost on every larger section -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}


variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {F : Probe ι}

omit [DecidableEq ι] in
theorem BddTwo.cap (h : BddTwo F) : ∃ a, JetCap univ F.env.val a 1 := by
  obtain ⟨M,hM⟩ := h.first
  obtain ⟨N,hN⟩ := h.second
  exact ⟨max M N,((norm_nonneg _).trans (hM 0)).trans (le_max_left _ _),
    zero_le_one,fun _ _ => h.smooth.contDiffAt,fun z _ => by
      simpa only [mul_one] using (hM z).trans (le_max_left M N),
    fun z _ => by simpa only [one_pow,mul_one] using (hN z).trans (le_max_right M N)⟩

omit [DecidableEq κ] [DecidableEq ι] in
theorem BddTwo.extend (h : BddTwo F) (e : ι ↪ κ) : BddTwo (F.extend e) := by
  let T : (κ → ℂ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  obtain ⟨a,ha⟩ := h.cap
  exact JetCap.probe (F:=F.extend e) (ha.comp (JetCap.clm T))

def enlarged (e : ι ↪ κ) (h : BddTwo F) : Symbol2 κ := (h.extend e).symbol

omit [DecidableEq ι] in
theorem enlarged_cyl (e : ι ↪ κ) (h : BddTwo F) :
    Cyl (Finset.univ.map e) (enlarged e h) := by
  apply cylindric
  intro z w he
  exact congrArg F.value (funext fun i => he (e i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem extend_put (e : ι ↪ κ) (F : Probe ι) (z : κ → ℂ) :
    (F.extend e).env.val ∘ put e z = F.env.val := by
  funext x
  change (F.value (put e z x ∘ e) : ℂ) = (F.value x : ℂ)
  rw [put_comp]

theorem enlarged_grad (e : ι ↪ κ) (h : BddTwo F) (i : ι) (z : κ → ℂ) :
    ((enlarged e h).grad (e i)).val z = (h.symbol.grad i).val (z ∘ e) := by
  have he := congrFun (grad_put e z (enlarged e h) i) (z ∘ e)
  rw [Function.comp_apply,put_self] at he
  exact he.symm.trans (by
    change annihilate i ((F.extend e).env.val ∘ put e z) (z ∘ e) = _
    rw [extend_put]
    exact (h.symbol.first i).eq _)

theorem enlarged_hess (e : ι ↪ κ) (h : BddTwo F) (i j : ι) (z : κ → ℂ) :
    ((enlarged e h).hess (e i) (e j)).val z = (h.symbol.hess i j).val (z ∘ e) := by
  have he := congrFun (hess_put e z (enlarged e h) i j) (z ∘ e)
  rw [Function.comp_apply,put_self] at he
  exact he.symm.trans (by
    change annihilate j (annihilate i ((F.extend e).env.val ∘ put e z)) (z ∘ e) = _
    rw [extend_put]
    change annihilate j (annihilate i h.symbol.env.val) (z ∘ e) = _
    rw [funext (h.symbol.first i).eq]
    exact (h.symbol.second i j).eq _)

theorem enlarged_cost (e : ι ↪ κ) (h : BddTwo F) (z : κ → ℂ) :
    secondCost (Finset.univ.map e) (enlarged e h) z =
      secondCost Finset.univ h.symbol (z ∘ e) := by
  simp only [secondCost,Finset.sum_map,enlarged_hess]

theorem enlarged_ordered (e : ι ↪ κ) (h : BddTwo F) (G : Symbol2 κ) (z : κ → ℂ) :
    ordered G (enlarged e h) z =
      ∑ i, conj ((G.grad (e i)).val z) * (h.symbol.grad i).val (z ∘ e) := by
  unfold ordered
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (by
    intro i _ hi
    rw [enlarged_cyl e h i hi z,mul_zero]),Finset.sum_map]
  simp only [enlarged_grad]

#print axioms enlarged_cost
#print axioms enlarged_ordered
end ADM.Quantum.Osgood
