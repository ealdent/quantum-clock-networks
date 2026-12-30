import ModularTime.CliffFlow

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : I → Op H} {f : I → V} {g : H} {n : ℕ} {x y : V} {A B : Op H}

variable {T : Type*} {L : T → V →ₗ[ℝ] V} {U : T → Op H}
variable {c s : T → ℝ}

theorem Lift.unit (p : Lift R f x A) (k : ‖x‖=1) (h : GramOn R g f n)
    {v : H} (u : v ∈ sector R g n) : A (A v)=v := by simpa [k] using p.sq h u

theorem Lift.skew (p : Lift R f x A) (q : Lift R f y B)
    (k : ⟪x,y⟫_ℝ=0) (h : GramOn R g f n)
    {v : H} (u : v ∈ sector R g n) : B (A v) = -A (B v) := by
  have b := p.ac q h u
  simp only [vector,k,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero] at b
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

theorem root_mem (R : I → Op H) (g : H) (n : ℕ) : g ∈ sector R g n :=
  branch_mem (l:=[]) (Nat.zero_le _)

theorem volume_fixed (D : Stationary R f g U L)
    (a : ∀ i, Bit (R i)) (h : GramOn R g f 1)
    (w : Plane L x y c s) (p : Lift R f x A) (q : Lift R f y B) (t : T) :
    U t (A (B g))=A (B g) := by
  have r := root_mem R g 1
  rw [D.action a h p t (w.translated p q t) (q.moves (root_mem R g 0)),
      D.action a h q t (w.translated' p q t) r,D.fixed]
  have k : (c t:ℂ)^2+(s t:ℂ)^2=1 := by exact_mod_cast w.circle t
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    p.unit w.first h r,q.unit w.second h r,p.skew q w.cross h r]
  calc
    _ = ((c t:ℂ)^2+(s t:ℂ)^2) • A (B g) := by module
    _ = A (B g) := by rw [k,one_smul]

theorem signs {z : ℂ} (m : z^2= -1) : z=Complex.I ∨ z= -Complex.I :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (m.trans Complex.I_sq.symm)

/-- No mass split on a rotating plane. We use only the relations on g
and one additional layer, as forced by depth four of the record. -/
theorem plane_sign (D : Stationary R f g U L) (e : g≠0)
    (a : ∀ i, Bit (R i)) (h : GramOn R g f 1)
    (w : Plane L x y c s) (p : Lift R f x A) (q : Lift R f y B) :
    ∃ z : ℂ, z^2= -1 ∧ B g=z • A g ∧ ∀ t, U t (A g)=((c t:ℂ)+z*s t) • A g := by
  obtain ⟨z,k⟩ := D.simple _ (volume_fixed D a h w p q)
  have r := root_mem R g 1
  have b : z^2= -1 := by
    have l : (z^2 + 1) • g=0 := by
      rw [add_smul,one_smul,sq,mul_smul,k,← map_smul,← map_smul,k,
        p.skew q w.cross h (q.moves (root_mem R g 0)),q.unit w.second h r,map_neg,
        p.unit w.first h r,neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp l).resolve_right e)
  have v := congrArg B k
  rw [map_smul,p.skew q w.cross h (q.moves (root_mem R g 0)),q.unit w.second h r] at v
  have l : B g=z • A g := by
    apply smul_right_injective _ (show z≠0 by intro t;rw [t] at b;norm_num at b)
    dsimp only
    rw [v,smul_smul,← sq,b,neg_one_smul]
  refine ⟨z,b,l,fun t => ?_⟩
  rw [D.action a h p t (w.translated p q t) r,D.fixed,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,l]
  module

end ModularTime.Clifford

