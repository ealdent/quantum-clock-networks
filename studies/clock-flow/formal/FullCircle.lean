import ClockFlow.NoDivision

/-! Full support of any continuous reparameterization, obtained
from the measured orthogonality, via a two-function Bézout identity. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}
open Filter Topology
variable {K : Set ℂ}

theorem resolve {a b : C(K,ℂ)} (h : ∀ t, a t ≠ 0 ∨ b t ≠ 0) :
    ∃ v w : C(K,ℂ), a*v + w*b = ContinuousMap.const K 1 := by
  let d := a*star a + b*star b
  have p (t : K) : d t ≠ 0 := by
    dsimp [d]
    rw [mul_conj,mul_conj,← ofReal_add,ofReal_eq_zero]
    rcases h t with g | g
    · exact (add_pos_of_pos_of_nonneg (normSq_pos.mpr g) (normSq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr g)).ne'
  let j : C(K,ℂ) := ⟨fun t => (d t)⁻¹,d.continuous.inv₀ p⟩
  refine ⟨star a*j,star b*j,?_⟩
  rw [show a*(star a*j)+star b*j*b=d*j by unfold d; ring]
  ext t
  exact mul_inv_cancel₀ (p t)

theorem Functions.zero (p : Functions K X) (q : C(K,ℂ)) : p.act q 0 = 0 := by
  let o := ContinuousMap.const K (0:ℂ)
  have k := p.mul q o (0:E)
  rw [mul_comm,p.mul] at k
  unfold o at k
  simpa only [p.scalar,zero_smul] using k.symm

theorem Functions.sub (p : Functions K X) (q r : C(K,ℂ)) (x : E) :
    p.act (q-r) x = p.act q x - p.act r x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← p.add,sub_add_cancel]

theorem Source.separates (h : Source U e) (p : Functions K X)
    (G : C(K,ℂ)) (g : ∀ x, p.act G x = U x) (inj : Function.Injective G)
    (un : ∀ t, ‖G t‖ = 1) (q : C(K,ℂ)) (hq : p.act q e = 0) :
    q = 0 := by
  ext t
  change q t = 0
  by_contra l
  let d := G - ContinuousMap.const K (G t)
  have k (u : K) : d u ≠ 0 ∨ q u ≠ 0 := by
    by_cases b : u = t
    · exact Or.inr (b.symm ▸ l)
    · exact Or.inl (sub_ne_zero.mpr (inj.ne b))
  obtain ⟨v,w,b⟩ := resolve k
  have r := congrArg (fun f => p.act f e) b
  dsimp only at r
  rw [p.add,p.mul,p.mul,hq,p.zero,add_zero,p.scalar,one_smul] at r
  unfold d at r
  rw [p.sub,g,p.scalar] at r
  exact h.no_division _ (un t) _ r

end ClockFlow.Calibration
