import JetWardBound

/-! # Ward descent for limiting Gram forms, including the alternating pair -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1300000

variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev Form (ι : Type) := Tensor ι →ₗ[ℝ] Tensor ι →ₗ[ℝ] ℝ

/-- The Ward conditions needed on an ordinary real Gram form. -/
structure Ward (o : ι) (B : Form ι) : Prop where
  symm : ∀ x y, B x y = B y x
  null : ∀ x, B x x = 0 → B x = 0
  skew : ∀ h, Trig h ∨ Fintype.card ι = 2 → ∀ x y, B ((slots o).action (fun _ => 1/2) h x) y +
    B x ((slots o).action (fun _ => 1/2) h y) = 0

namespace Ward
variable {o : ι} {B : Form ι} (e : Ward o B) {n : ℕ}
include e

theorem shorten (hk : (slots o).layer (n+1) ≤ LinearMap.ker B)
    (hw : 1 < (∑ _i : ι, (1/2 : ℝ)) + n) :
    (slots o).layer n ≤ LinearMap.ker B := by
  let w : ι → ℝ := fun _ => 1/2
  have eq (a : R) (ha : Trig a) x (hx : x ∈ (slots o).layer n) :
      B ((slots o).action w a x) = B ((slots o).line.rho ((∑ i, w i) + n) a x) := by
    have h := LinearMap.mem_ker.mp (hk ((slots o).error_mem w ha hx))
    rw [Slots.error_apply,map_sub,sub_eq_zero] at h
    exact h
  have l : (slots o).line.Ward ((slots o).layer n) ((∑ i, w i) + n) B := by
    refine ⟨fun u _ hx => (slots o).coefficient o u hx,fun _ hx => (slots o).total_mem hx,?_⟩
    intro a ha x y hx hy
    rw [← eq a ha x hx,e.symm x,← eq a ha y hy,e.symm _ x]
    exact e.skew a (Or.inl ha) x y
  intro x hx
  exact LinearMap.mem_ker.mpr (e.null x (l.vanish hw hx hx))

theorem higher (hcard : 3 ≤ Fintype.card ι)
    (hk : (slots o).layer n ≤ LinearMap.ker B) : B = 0 := by
  induction n with
  | zero =>
    exact LinearMap.ext fun x => LinearMap.mem_ker.mp (hk (Slots.Level.base x))
  | succ n ih =>
    apply ih (e.shorten hk ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem one (hcard : 2 ≤ Fintype.card ι)
    (hk : (slots o).layer n ≤ LinearMap.ker B) : (slots o).layer 1 ≤ LinearMap.ker B := by
  induction n with
  | zero => exact fun x _ => hk (Slots.Level.base x)
  | succ n ih =>
    cases n with
    | zero => exact hk
    | succ n =>
      apply ih (e.shorten hk ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem transport (hcard : Fintype.card ι = 2) {x : Tensor ι} (hx : B x = 0) (h : R) :
    B ((slots o).action (fun _ => 1/2) h x) = 0 := by
  apply LinearMap.ext
  intro y
  simpa only [hx,LinearMap.zero_apply,add_zero] using e.skew h (Or.inr hcard) x y

theorem slide_all (hcard : Fintype.card ι = 2)
    (hk : (slots o).layer n ≤ LinearMap.ker B) (i : ι) (u : R) (x : Tensor ι) :
    B ((slots o).gap i u x) = 0 := by
  have base (v : R) (hv : Coord v) (y : Tensor ι) :
      B ((slots o).gap i v y) = 0 :=
    LinearMap.mem_ker.mp (e.one hcard.ge hk (Slots.Level.jump i hv (Slots.Level.base y)))
  have gain (a v : R) (hv : Coord v) : B ((slots o).gap i (a*d v) x) = 0 := by
    let w : ι → ℝ := fun _ => 1/2
    have hz := e.transport hcard (base v hv x) a
    have he : (slots o).action w a ((slots o).gap i v x) =
        (slots o).gap i v ((slots o).action w a x) + (slots o).gap i (a*d v) x := by
      rw [Slots.gap_apply,map_sub,Slots.action_m,Slots.action_m,
        Slots.gap_apply,Slots.gap_apply]
      abel
    rw [he,map_add,base v hv,zero_add] at hz
    exact hz
  have hu : u = (u*c)*d s + (-(u*s))*d c := by
    rw [ds,dc]
    have h : s^2+c^2=1 := circle 0
    calc
      u = u*(s^2+c^2) := by rw [h,mul_one]
      _ = _ := by ring
  rw [hu,Slots.gap_add,map_add,gain _ s .sin,gain _ c .cos,add_zero]

omit e in
theorem pair {B : Form (Fin 2)} (e : Ward 0 B)
    (hk : (slots (0:Fin 2)).layer n ≤ LinearMap.ker B)
    (halt : ∀ f g : R, B (pure ![f,g]) = -B (pure ![g,f])) (f g : R) :
    B (pure ![f,g]) = 0 := by
  have bal (u v : R) : B (pure ![u,v]) = B (pure ![1,u*v]) := by
    have h := e.slide_all (by decide) hk 1 u (pure ![1,v])
    rw [slide_pure,slide,map_sub,sub_eq_zero] at h
    have ea : Function.update (![1,v] : Fin 2 → R) 1 (u * ![1,v] 1) = ![1,u*v] := by
      ext i
      fin_cases i <;> simp
    have eb : Function.update (![1,v] : Fin 2 → R) 0 (u * ![1,v] 0) = ![u,v] := by
      ext i
      fin_cases i <;> simp
    rw [ea,eb] at h
    exact h.symm
  have he : B (pure ![f,g]) = B (pure ![g,f]) := by
    rw [bal f g,bal g f,mul_comm]
  apply LinearMap.ext
  intro y
  have a := LinearMap.congr_fun (halt f g) y
  rw [LinearMap.neg_apply,← he] at a
  rw [LinearMap.zero_apply]
  linarith

#print axioms higher
#print axioms pair
end Ward
end ADM.Quantum.JetWard.Regulated
