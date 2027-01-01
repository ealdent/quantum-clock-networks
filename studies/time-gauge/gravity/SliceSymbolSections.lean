import SliceSymbolNormal

/-! # Point tests on a coordinate-stable space of sections -/
noncomputable section
namespace ADM.Slice.Symbol

open Module

variable {Ω E : Type*} [AddCommGroup E] [Module ℂ E]
variable {D : Submodule ℂ (Ω → E)} {p q : Ω → ℂ}
variable {H K P Q : End ℂ D} {A B : Ω → End ℂ E}

/-- The common domain need only be stable under the two scalar multiplications tested. -/
def Stable (D : Submodule ℂ (Ω → E)) (p : Ω → ℂ) : Prop :=
  ∀ w : D, (fun u => p u • w.val u) ∈ D

def mult (hp : Stable D p) : End ℂ D where
  toFun w := ⟨_, hp w⟩
  map_add' w v := by
    apply Subtype.ext
    funext u
    exact smul_add (p u) (w.val u) (v.val u)
  map_smul' c w := by
    apply Subtype.ext
    funext u
    exact smul_comm (p u) c (w.val u)

def evaluation (D : Submodule ℂ (Ω → E)) (o : Ω) : D →ₗ[ℂ] E :=
  (LinearMap.proj o).comp D.subtype

theorem eval_mult (hp : Stable D p) (w : D) (o : Ω) :
    evaluation D o (mult hp w) = p o • evaluation D o w := rfl

theorem mult_commute (hp : Stable D p) (hq : Stable D q) :
    mult hp * mult hq = mult hq * mult hp := by
  ext w u
  exact smul_comm (p u) (q u) (w.val u)

theorem eval_surjective (o : Ω) (hc : ∀ v : E, (fun _ : Ω => v) ∈ D) :
    Function.Surjective (evaluation D o) :=
  fun v => ⟨⟨_, hc v⟩, rfl⟩

/-- The fiber action may depend on the entire surface. It need not commute
with any other fiber action. -/
def Acts (U : End ℂ D) (A : Ω → End ℂ E) : Prop :=
  ∀ (o : Ω) (w : D), evaluation D o (U w) = A o (evaluation D o w)

theorem Acts.commutes (ha : Acts H A) (hp : Stable D p) :
    br H (mult hp) = 0 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext o
  change evaluation D o (br H (mult hp) w) = 0
  rw [br_apply, map_sub, ha, eval_mult, eval_mult, ha, map_smul, sub_self]

theorem Acts.order_zero (ha : Acts H A) (hp : Stable D p) (hq : Stable D q) :
    OrderZero H (mult hp) (mult hq) :=
  ⟨ha.commutes hp, ha.commutes hq⟩

/-- Product rule on a single scalar multiplier, with the coefficient acting
from the left. It does not prescribe how H differentiates operator products. -/
def Leibniz (H : End ℂ D) (hp : Stable D p) (A : Ω → End ℂ E) : Prop :=
  ∀ (o : Ω) (w : D), (H (mult hp w)).val o = p o • (H w).val o + A o (w.val o)

theorem Leibniz.acts {hp : Stable D p} (hl : Leibniz H hp A) :
    Acts (br H (mult hp)) A := by
  intro o w
  rw [br_apply, map_sub, eval_mult]
  change (H (mult hp w)).val o - p o • (H w).val o = A o (w.val o)
  rw [hl, add_sub_cancel_left]

theorem Leibniz.first {hp : Stable D p} (hl : Leibniz H hp A) (hq : Stable D q) :
    FirstOrder H (mult hp) (mult hq) :=
  hl.acts.commutes hq

theorem Leibniz.principal {hp : Stable D p} {hq : Stable D q}
    (hl : Leibniz H hp A) (hr : Leibniz H hq B) (o : Ω) :
    Principal (evaluation D o) H (mult hp) (mult hq) (A o) (B o) :=
  ⟨hl.first hq, hl.acts o, hr.acts o⟩

theorem Leibniz.add_fiber {hp : Stable D p} (hl : Leibniz H hp A) (hk : Acts K B) :
    Leibniz (H + K) hp A := by
  intro o w
  change (H (mult hp w)).val o + evaluation D o (K (mult hp w)) =
    p o • ((H w).val o + evaluation D o (K w)) + A o (w.val o)
  rw [hl, hk, hk, eval_mult, map_smul, smul_add]
  exact add_right_comm _ _ _

/-- A centered evaluation coordinate of a marked family of embeddings.
Take the covector to be a coordinate projection for a single component. -/
def coord (χ : Ω → Surface) (o : Ω) (x : X) (μ : V →L[ℝ] ℝ) (u : Ω) : ℂ :=
  ((μ (χ u x) - μ (χ o x) : ℝ) : ℂ)

theorem centered_coord {χ : Ω → Surface} {o : Ω} {x : X} {μ : V →L[ℝ] ℝ}
    (hp : Stable D (coord χ o x μ)) :
    Centered (evaluation D o) (mult hp) := by
  intro w
  simp [eval_mult, coord]

theorem product_apply (hp : Stable D p) (hq : Stable D q) (w : D) (o : Ω) :
    (mult hp (mult hq w)).val o = (p o * q o) • w.val o := (mul_smul _ _ _).symm

#print axioms Leibniz.principal
#print axioms Leibniz.add_fiber
#print axioms centered_coord
end ADM.Slice.Symbol
