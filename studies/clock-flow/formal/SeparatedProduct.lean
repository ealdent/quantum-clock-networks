import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Basic

/-! Multiplication of limiting characteristic functions by forming
a local product whose two parts are moved far apart. -/
noncomputable section
namespace ClockFlow.Matter
open Filter Topology Set
variable {A : Type*} [Monoid A] [StarMul A]

def corr (w : A → ℂ) (T : A → A) (a : A) := w (star a*T a)

theorem separate (w : A → ℂ) (T : A → A) (t : ℕ → A → A)
    (a b : A) (law : ∀ x y, T (x*y)=T x*T y)
    (comm : ∀ n x, T (t n x)=t n (T x))
    (mul : ∀ n x y, t n (x*y)=t n x*t n y) (adj : ∀ n x, t n (star x)=star (t n x))
    (apart : ∀ᶠ n in atTop, Commute (star (t n b)) (star a*T a))
    (cluster : Tendsto (fun n => w ((star a*T a)*t n (star b*T b))) atTop
      (𝓝 (w (star a*T a)*w (star b*T b)))) :
    Tendsto (fun n => corr w T (a*t n b)) atTop (𝓝 (corr w T a*corr w T b)) := by
  apply cluster.congr'
  filter_upwards [apart] with n p
  simp only [corr,star_mul,law,comm,mul,adj]
  rw [← mul_assoc,← p.eq]
  simp only [mul_assoc]

end ClockFlow.Matter
