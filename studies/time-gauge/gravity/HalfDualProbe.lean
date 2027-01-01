import HalfProbe
import HalfProbeFinite
import HalfPure

/-!
# Probes on the actual ADM domain

Every smeared label remains admissible after freezing its infinitesimal
shift at a prescribed smooth field. A negative-weight label can also be
multiplied by a weight-zero probe of arbitrarily high order.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1020000

def smear (x : R) (a : L) := region.constant x * a
def hit (a : L) (u : R) : L :=
  region.along (pack (Symbol.v metric scalar (fun i => region.constant (Algebraic.axisX u i)))) a

theorem hit_read (a : L) (u : R) (z : Q) : region.read z (hit a u) = jet a z u := by
  rw [hit,Region.read_along]
  rfl

theorem hit_smear (x : R) (a : L) (u : R) : hit (smear x a) u = smear x (hit a u) := by
  apply region.extForm
  intro z
  rw [hit_read,smear,jet_test,smear,map_mul,Region.read_const,hit_read]

theorem smear_smear (x y : R) (a : L) : smear x (smear y a) = smear (y*x) a := by
  unfold smear
  rw [map_mul]
  ring

theorem smear_one (a : L) : smear 1 a = a := by rw [smear,map_one,one_mul]

theorem smear_sub (x : R) (a b : L) : smear x (a-b) = smear x a - smear x b :=
  by unfold smear; ring

def deriv (u : R) : Module.End ℂ Wave := Complex.I • D (Algebraic.axisX u)

theorem deriv_atom (u : R) (a : L) : deriv u (atom a) = atom (hit a u) := by
  have d := LinearMap.congr_fun (HJ.Oscillation.shift_mult (tangent (Algebraic.axisX u)) a) seed
  change D _ (mult a seed) - mult a (D _ seed) = (-Complex.I) • mult _ seed at d
  rw [mult_seed,D_seed,map_zero,sub_zero,mult_seed] at d
  rw [deriv,LinearMap.smul_apply,d,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  apply Subtype.ext
  funext z
  rw [atom_apply,atom_apply,Algebraic.velocity_value]
  change _ = (avg (region.read z (hit a u)):ℂ)
  rw [hit_read]
  rfl

theorem deriv_mult (u : R) (a : L) (p : Wave) :
    deriv u (mult a p) = mult (hit a u) p + mult a (deriv u p) := by
  have e := deriv_atom u a
  rw [deriv,LinearMap.smul_apply] at e
  rw [deriv,LinearMap.smul_apply,shift_step,smul_add,LinearMap.smul_apply,
    ← map_smul,← waveMul_atom (hit _ _),← e]
  congr 1
  apply Subtype.ext
  funext z
  change Complex.I * (_ * _) = Complex.I * _ * _
  rw [mul_assoc]

/-- A generator whose every smearing represents a test, even when the
particular local representative need not itself belong to G. -/
def Movable (G : L → Prop) (a : L) := ∀ x, atom (smear x a) ∈ domain G

structure Stable (G : L → Prop) : Prop where
  low : ∀ {a}, Low a → G a
  rep : ∀ {a}, G a → ∃ b, Movable G b ∧ atom a = atom b
  shift : ∀ (u : R) p, p ∈ domain G → deriv u p ∈ domain G

variable {G : L → Prop} {a : L}

theorem Movable.atom_mem (h : Movable G a) : atom a ∈ domain G := by
  simpa only [smear_one] using h 1

theorem Movable.smear (h : Movable G a) (x : R) : Movable G (Dual.smear x a) := by
  intro y
  rw [smear_smear]
  exact h _

theorem Movable.hit (h : Movable G a) (s : Stable G) (u : R) : Movable G (Dual.hit a u) := by
  intro x
  rw [← hit_smear,← deriv_atom]
  exact s.shift u _ (h x)

def Negative (a : L) := ∃ d, Pure a d ∧ d < 0
theorem Negative.movable (h : Negative a) (low : ∀ {a}, Low a → G a) : Movable G a := by
  obtain ⟨d,e,l⟩ := h
  exact fun x => atom_mem (low ⟨d,l,e x⟩)

theorem half_stable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ)) :
    Stable (Allowed (effective u Λ)) := by
  refine ⟨fun h => Or.inl h,?_,?_⟩
  · intro a h
    rcases h with h | ⟨N,h⟩
    · obtain ⟨b,d,e,l,r⟩ := h.pure
      exact ⟨b,Negative.movable ⟨d,e,l⟩ (fun k => Or.inl k),r⟩
    · refine ⟨generator (effective u Λ) N,?_,?_⟩
      · intro x
        have he : smear x (generator (effective u Λ) N) = generator (effective u Λ) (x*N) := by
          simp only [smear,generator,smearedHalf,map_mul,mul_assoc]
        rw [he]
        exact atom_mem (generator_allowed _ _)
      · apply Subtype.ext
        funext z
        rw [atom_apply,← ofLabel_eval,h,atom_apply,ofLabel_eval]
  · intro u p hp
    exact (domain _).smul_mem _ ((spatial_map s (Algebraic.axisX u)).closed p hp)

/-- Iterated commutation, realized before the spatial integral. -/
def high (t : R) (a : L) : ℕ → R → L
  | 0, u => hit a u
  | k+1, u => high t a k (t*u) - smear t (high t a k u)

theorem read_difference (z : Q) (a b : L) :
    region.read z (a-b) = region.read z a - region.read z b := by
  rw [eq_sub_iff_add_eq,← map_add,show a-b+b = a by ring]

theorem high_read (t : R) (a : L) (k : ℕ) (u : R) (z : Q) :
    region.read z (high t a k u) = (delta t)^[k] (jet a z) u := by
  induction k generalizing u with
  | zero => exact hit_read a u z
  | succ k ih =>
    rw [high,smear,read_difference,map_mul,Region.read_const,ih,ih,top_succ]

theorem high_finite (a : L) : ∃ r : ℕ, ∀ t k, r ≤ k → ∀ u, high t a k u = 0 := by
  obtain ⟨r,hr⟩ := finite_jet a
  refine ⟨r,?_⟩
  intro t k h u
  apply region.extForm
  intro z
  rw [high_read,top_extend t _ h (hr t z),map_zero]
  rfl

theorem high_mul (t : R) (a b : L) (k : ℕ) (u : R) :
    high t (a*b) k u = b * high t a k u + a * high t b k u := by
  apply region.extForm
  intro z
  have e : jet (a*b) z =
      fun v => region.read z b * jet a z v + region.read z a * jet b z v := by
    funext v
    rw [jet_mul,mul_comm (jet a z v)]
  rw [high_read,e,top_add,top_mul,top_mul,map_add,map_mul,map_mul,high_read,high_read]

theorem Negative.probes (ha : Negative a) :
    ∃ r : ℕ, ∀ k ≥ r, ∃ b, Negative b ∧ ∀ t,
      (∀ u, high t b (k+1) u = 0) ∧
      high t b k 1 = (k.factorial : ℝ) • smear ((chart.d 0 t)^k) a := by
  obtain ⟨d,h,l⟩ := ha
  obtain ⟨r,hr⟩ := high_finite a
  refine ⟨r+2,?_⟩
  intro k hk
  obtain ⟨b,hb,hj⟩ := principal_probe k (by omega)
  refine ⟨a*b,⟨d+0,h.mul hb,by simpa only [add_zero]⟩,?_⟩
  intro t
  constructor
  · intro u
    rw [high_mul,hr t _ (by omega),mul_zero,zero_add]
    have e : high t b (k+1) u = 0 := by
      apply region.extForm
      intro z
      rw [high_read,(hj z t).1,map_zero]
      rfl
    rw [e,mul_zero]
  · rw [high_mul,hr t _ (by omega),mul_zero,zero_add]
    apply region.extForm
    intro z
    rw [map_mul,high_read,(hj z t).2,mul_one,smear,map_smul,map_mul,Region.read_const,
      mul_smul_comm,mul_comm]

#print axioms deriv_mult
#print axioms Movable.hit
#print axioms half_stable
#print axioms Negative.probes
end ADM.Quantum.Half.Dual
