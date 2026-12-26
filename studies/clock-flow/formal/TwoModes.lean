import ClockFlow.RareBudget

/-! Two real amplitudes in a one-particle fiber. No absolute scale
is needed on the vector. Both probabilities use the same denominator. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

abbrev Beam := ℝ × ℝ
def weight (x : Beam) := x.1^2+x.2^2
def source (u : ℝ) : Beam := (1,u)
def projection (u : ℝ) (x : Beam) : Beam :=
  ((u*x.1+x.2)/(1+u^2)*u,(u*x.1+x.2)/(1+u^2))
def A (H u : ℝ) (x : Beam) : Beam := x-(1-eps H) • projection u x
def B (s : ℝ) (x : Beam) : Beam := (eps s*x.1,x.2)
def cost (H s u : ℝ) (x : Beam) := H*weight (projection u x)+s*x.1^2
def front (H s u : ℝ) := weight (A H u (B s (source u)))
def back (H s u : ℝ) := weight (B s (A H u (source u)))

theorem project (u : ℝ) (x : Beam) :
    projection u (projection u x)=projection u x ∧
    weight (projection u x)+weight (x-projection u x)=weight x := by
  constructor
  · ext <;> simp only [projection] <;> field_simp <;> ring
  simp [weight,projection]
  field_simp
  ring

namespace Model
variable (l : Model E s t H)
include l

theorem energy (d : u^2=t) : cost H s u (source u)=E*weight (source u) := by
  have h := l.positive
  have a : u ≠ 0 := by rintro rfl; norm_num at d; linarith
  simp only [cost,source,projection,weight,d,l.high,depth,l.choose,one_pow,mul_one]
  rw [← d]
  field_simp
  ring

theorem pass (d : u^2=t) : front H s u=eps H^2*t*(1+t) := by
  have h := l.positive
  have n : projection u (B s (source u))=B s (source u) := by
    ext <;> simp [projection,B,source,← l.filter,d] <;> field_simp <;> nlinarith
  rw [front,A,n]
  simp [B,source,weight,← l.filter]
  rw [← d]
  ring

theorem other (d : u^2=t) :
    t*((1-t-2*eps H)/(1+t))^2 ≤ back H s u := by
  apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _) :
    (B s (A H u (source u))).2^2 ≤ back H s u)
  have h := l.positive
  simp [B,A,projection,source,d]
  apply le_of_eq
  rw [← d]
  field_simp
  ring

end Model
end ClockFlow.Rare
