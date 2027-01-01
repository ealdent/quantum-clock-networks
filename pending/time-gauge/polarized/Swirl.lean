import Curvature

/- **Einstein's equations in four dimensions for waves with both polarizations.** The metric is `e^H (e^γ (-dτ² + dρ²) + ρ² dφ²) + e^{-H} (dz + A dφ)²`. The function `A` ties the angle to the length along the axis. It is zero for one polarization. The file proves that the Ricci tensor vanishes away from the axis if `H`, `A` and `γ` obey three pairs of equations. -/
namespace Swirl
open Curvature

/-- A function of the time and the distance together with its two derivatives. -/
structure Jet where
  f : ℝ → ℝ → ℝ
  ft : ℝ → ℝ → ℝ
  fr : ℝ → ℝ → ℝ

namespace Jet
instance : Zero Jet := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩
instance : Add Jet := ⟨fun x y => ⟨fun t r => x.f t r + y.f t r, fun t r => x.ft t r + y.ft t r, fun t r => x.fr t r + y.fr t r⟩⟩
instance : Neg Jet := ⟨fun x => ⟨fun t r => -x.f t r, fun t r => -x.ft t r, fun t r => -x.fr t r⟩⟩
instance : Mul Jet := ⟨fun x y => ⟨fun t r => x.f t r * y.f t r, fun t r => x.ft t r * y.f t r + x.f t r * y.ft t r, fun t r => x.fr t r * y.f t r + x.f t r * y.fr t r⟩⟩
/-- A number. -/
def num (c : ℝ) : Jet := ⟨fun _ _ => c, fun _ _ => 0, fun _ _ => 0⟩
/-- The distance and its inverse. -/
def far : Jet := ⟨fun _ r => r, fun _ _ => 0, fun _ _ => 1⟩
noncomputable def near : Jet := ⟨fun _ r => r⁻¹, fun _ _ => 0, fun _ r => -(r ^ 2)⁻¹⟩
/-- The exponential. -/
noncomputable def exp (x : Jet) : Jet := ⟨fun t r => Real.exp (x.f t r), fun t r => Real.exp (x.f t r) * x.ft t r, fun t r => Real.exp (x.f t r) * x.fr t r⟩

variable (x y : Jet) (t r c : ℝ)
@[simp] theorem zero_f : (0 : Jet).f t r = 0 := rfl
@[simp] theorem zero_ft : (0 : Jet).ft t r = 0 := rfl
@[simp] theorem zero_fr : (0 : Jet).fr t r = 0 := rfl
@[simp] theorem add_f : (x + y).f t r = x.f t r + y.f t r := rfl
@[simp] theorem add_ft : (x + y).ft t r = x.ft t r + y.ft t r := rfl
@[simp] theorem add_fr : (x + y).fr t r = x.fr t r + y.fr t r := rfl
@[simp] theorem neg_f : (-x).f t r = -x.f t r := rfl
@[simp] theorem neg_ft : (-x).ft t r = -x.ft t r := rfl
@[simp] theorem neg_fr : (-x).fr t r = -x.fr t r := rfl
@[simp] theorem mul_f : (x * y).f t r = x.f t r * y.f t r := rfl
@[simp] theorem mul_ft : (x * y).ft t r = x.ft t r * y.f t r + x.f t r * y.ft t r := rfl
@[simp] theorem mul_fr : (x * y).fr t r = x.fr t r * y.f t r + x.f t r * y.fr t r := rfl
@[simp] theorem num_f : (num c).f t r = c := rfl
@[simp] theorem num_ft : (num c).ft t r = 0 := rfl
@[simp] theorem num_fr : (num c).fr t r = 0 := rfl
@[simp] theorem far_f : far.f t r = r := rfl
@[simp] theorem far_ft : far.ft t r = 0 := rfl
@[simp] theorem far_fr : far.fr t r = 1 := rfl
@[simp] theorem near_f : near.f t r = r⁻¹ := rfl
@[simp] theorem near_ft : near.ft t r = 0 := rfl
@[simp] theorem near_fr : near.fr t r = -(r ^ 2)⁻¹ := rfl
@[simp] theorem exp_f : (exp x).f t r = Real.exp (x.f t r) := rfl
@[simp] theorem exp_ft : (exp x).ft t r = Real.exp (x.f t r) * x.ft t r := rfl
@[simp] theorem exp_fr : (exp x).fr t r = Real.exp (x.f t r) * x.fr t r := rfl

/-- The two derivatives are right. -/
def Fits (x : Jet) : Prop := Two x.f x.ft x.fr

variable {x y}
theorem fits_zero : Fits 0 := Two.zero
theorem fits_num : Fits (num c) := fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
theorem fits_far : Fits far := fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_id _⟩
theorem fits_near : Fits near := fun _ _ hr => ⟨hasDerivAt_const _ _, hasDerivAt_inv hr.ne'⟩
theorem Fits.add (hx : Fits x) (hy : Fits y) : Fits (x + y) := fun t r hr => ⟨(hx t r hr).1.fun_add (hy t r hr).1, (hx t r hr).2.fun_add (hy t r hr).2⟩
theorem Fits.neg (hx : Fits x) : Fits (-x) := fun t r hr => ⟨(hx t r hr).1.fun_neg, (hx t r hr).2.fun_neg⟩
theorem Fits.mul (hx : Fits x) (hy : Fits y) : Fits (x * y) := fun t r hr => ⟨(hx t r hr).1.fun_mul (hy t r hr).1, (hx t r hr).2.fun_mul (hy t r hr).2⟩
theorem Fits.exp (hx : Fits x) : Fits (exp x) := fun t r hr => ⟨(hx t r hr).1.exp, (hx t r hr).2.exp⟩
end Jet
open Jet

/-- The functions of a wave with both polarizations: `H`, its derivatives `P`, `Q` and `R`, `W`, `U`, the function `A`, its derivatives `B`, `C` and `I`, `J`, `K`, and `γ`. -/
structure Parts where
  (H P Q R W U A B C I J K γ : ℝ → ℝ → ℝ)

namespace Parts
variable (p : Parts)
def h : Jet := ⟨p.H, p.P, p.Q⟩
def ht : Jet := ⟨p.P, p.R, p.W⟩
def hr : Jet := ⟨p.Q, p.W, p.U⟩
def a : Jet := ⟨p.A, p.B, p.C⟩
def at' : Jet := ⟨p.B, p.I, p.J⟩
def ar : Jet := ⟨p.C, p.J, p.K⟩
/-- The factor `e^{-2H}`. -/
noncomputable def small : Jet := exp (-p.h) * exp (-p.h)
/-- The derivatives of `γ` that Einstein's equations ask for. -/
noncomputable def ct : Jet := far * (p.ht * p.hr) + p.small * near * (p.at' * p.ar)
noncomputable def cr : Jet := num (1 / 2) * (far * (p.ht * p.ht + p.hr * p.hr) + p.small * near * (p.at' * p.at' + p.ar * p.ar))
noncomputable def c : Jet := ⟨p.γ, p.ct.f, p.cr.f⟩

/-- The metric in the coordinates `τ, ρ, φ, z`. -/
noncomputable def grid : Matrix (Fin 4) (Fin 4) Jet :=
  !![-(exp p.h * exp p.c), 0, 0, 0; 0, exp p.h * exp p.c, 0, 0;
     0, 0, exp p.h * (far * far) + exp (-p.h) * (p.a * p.a), exp (-p.h) * p.a; 0, 0, exp (-p.h) * p.a, exp (-p.h)]

noncomputable def metric (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (p.grid i j).f (x 0) (x 1)

/-- The inverse of the metric. -/
noncomputable def under (t r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let h := Real.exp (p.H t r); let m := Real.exp (p.γ t r); let a := p.A t r
  !![-(h * m)⁻¹, 0, 0, 0; 0, (h * m)⁻¹, 0, 0; 0, 0, (h * r ^ 2)⁻¹, -(a / (h * r ^ 2)); 0, 0, -(a / (h * r ^ 2)), h + a ^ 2 / (h * r ^ 2)]

/-- The Christoffel symbols, written out. -/
noncomputable def table (i j k : Fin 4) : Jet :=
  let half := num (1 / 2)
  let u := half * (p.ht + p.ct)
  let v := half * (p.hr + p.cr)
  let g := half * exp (-p.c)
  let s := g * p.small
  let x := half * (p.small * (near * near))
  (![!![u, v, 0, 0; v, u, 0, 0;
        0, 0, g * (far * far * p.ht) + s * (num 2 * (p.a * p.at') + -(p.a * p.a * p.ht)), s * (p.at' + -(p.a * p.ht)); 0, 0, s * (p.at' + -(p.a * p.ht)), -(s * p.ht)],
     !![v, u, 0, 0; u, v, 0, 0;
        0, 0, -(g * (num 2 * far + far * far * p.hr) + s * (num 2 * (p.a * p.ar) + -(p.a * p.a * p.hr))), -(s * (p.ar + -(p.a * p.hr))); 0, 0, -(s * (p.ar + -(p.a * p.hr))), s * p.hr],
     !![0, 0, half * p.ht + x * (p.a * p.at'), x * p.at'; 0, 0, half * p.hr + near + x * (p.a * p.ar), x * p.ar;
        half * p.ht + x * (p.a * p.at'), half * p.hr + near + x * (p.a * p.ar), 0, 0; x * p.at', x * p.ar, 0, 0],
     !![0, 0, half * p.at' + -(p.a * p.ht) + -(x * (p.a * p.a * p.at')), -(half * p.ht + x * (p.a * p.at')); 0, 0, half * p.ar + -(p.a * p.hr) + -(p.a * near) + -(x * (p.a * p.a * p.ar)), -(half * p.hr + x * (p.a * p.ar));
        half * p.at' + -(p.a * p.ht) + -(x * (p.a * p.a * p.at')), half * p.ar + -(p.a * p.hr) + -(p.a * near) + -(x * (p.a * p.a * p.ar)), 0, 0; -(half * p.ht + x * (p.a * p.at')), -(half * p.hr + x * (p.a * p.ar)), 0, 0]] : Fin 4 → Matrix (Fin 4) (Fin 4) Jet) i j k

/-- **Einstein's equations for the parts.** -/
structure Wave : Prop where
  height : Fits p.h
  heightT : Fits p.ht
  heightR : Fits p.hr
  shift : Fits p.a
  shiftT : Fits p.at'
  shiftR : Fits p.ar
  rate : Fits p.c
  wave : ∀ t r, 0 < r → p.R t r = p.U t r + p.Q t r / r - Real.exp (-p.H t r) ^ 2 / r ^ 2 * (p.B t r ^ 2 - p.C t r ^ 2)
  turn : ∀ t r, 0 < r → p.I t r = p.K t r - p.C t r / r - 2 * p.Q t r * p.C t r + 2 * p.P t r * p.B t r

variable {p}
theorem metric_inv (x : Fin 4 → ℝ) (hx : 0 < x 1) : (p.metric x)⁻¹ = p.under (x 0) (x 1) := by
  refine Matrix.inv_eq_right_inv ?_
  have r0 : x 1 ≠ 0 := hx.ne'
  have p1 := (Real.exp_pos (p.H (x 0) (x 1))).ne'
  have p2 := (Real.exp_pos (p.γ (x 0) (x 1))).ne'
  ext i j
  simp only [metric, under, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [grid, h, c, a, Real.exp_neg] <;> field_simp <;> ring

theorem part_grid (w : p.Wave) (i j k : Fin 4) {x : Fin 4 → ℝ} (hx : 0 < x 1) : part i (fun y => p.metric y j k) x = ![(p.grid j k).ft (x 0) (x 1), (p.grid j k).fr (x 0) (x 1), 0, 0] i := by
  refine part_two (?_ : Fits (p.grid j k)) i hx
  have e1 := w.height.exp
  have e2 := w.height.neg.exp
  have e3 := w.rate.exp
  fin_cases j <;> fin_cases k <;> first | exact fits_zero | exact (e1.mul e3).neg | exact e1.mul e3 | exact e2.mul w.shift | exact e2 | exact (e1.mul (fits_far.mul fits_far)).add (e2.mul (w.shift.mul w.shift))

/-- The defining sum of the Christoffel symbols, in numbers. -/
noncomputable def raw (p : Parts) (i j k : Fin 4) (t r : ℝ) : ℝ :=
  ∑ l, p.under t r i l / 2 * (![(p.grid l k).ft t r, (p.grid l k).fr t r, 0, 0] j + ![(p.grid l j).ft t r, (p.grid l j).fr t r, 0, 0] k - ![(p.grid j k).ft t r, (p.grid j k).fr t r, 0, 0] l)

theorem raw_christoffel (w : p.Wave) (i j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : christoffel p.metric i j k x = raw p i j k (x 0) (x 1) := by
  rw [christoffel, metric_inv x hx, raw]
  simp only [part_grid w _ _ _ hx]

theorem raw_zero (j k : Fin 4) {t r : ℝ} (r0 : r ≠ 0) : raw p 0 j k t r = (p.table 0 j k).f t r := by
  have p1 := (Real.exp_pos (p.H t r)).ne'
  have p2 := (Real.exp_pos (p.γ t r)).ne'
  rw [raw, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> simp [under, grid, table, h, ht, hr, c, ct, cr, a, at', ar, small, Real.exp_neg] <;> field_simp <;> ring

theorem raw_one (j k : Fin 4) {t r : ℝ} (r0 : r ≠ 0) : raw p 1 j k t r = (p.table 1 j k).f t r := by
  have p1 := (Real.exp_pos (p.H t r)).ne'
  have p2 := (Real.exp_pos (p.γ t r)).ne'
  rw [raw, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> simp [under, grid, table, h, ht, hr, c, ct, cr, a, at', ar, small, Real.exp_neg] <;> field_simp <;> ring

theorem raw_two (j k : Fin 4) {t r : ℝ} (r0 : r ≠ 0) : raw p 2 j k t r = (p.table 2 j k).f t r := by
  have p1 := (Real.exp_pos (p.H t r)).ne'
  have p2 := (Real.exp_pos (p.γ t r)).ne'
  rw [raw, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> simp [under, grid, table, h, ht, hr, c, ct, cr, a, at', ar, small, Real.exp_neg] <;> field_simp <;> ring

theorem raw_three (j k : Fin 4) {t r : ℝ} (r0 : r ≠ 0) : raw p 3 j k t r = (p.table 3 j k).f t r := by
  have p1 := (Real.exp_pos (p.H t r)).ne'
  have p2 := (Real.exp_pos (p.γ t r)).ne'
  rw [raw, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> simp [under, grid, table, h, ht, hr, c, ct, cr, a, at', ar, small, Real.exp_neg] <;> field_simp <;> ring

/-- **The Christoffel symbols.** -/
theorem symbols (w : p.Wave) (i j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : christoffel p.metric i j k x = (p.table i j k).f (x 0) (x 1) := by
  rw [raw_christoffel w _ _ _ x hx]
  fin_cases i
  · exact raw_zero j k hx.ne'
  · exact raw_one j k hx.ne'
  · exact raw_two j k hx.ne'
  · exact raw_three j k hx.ne'

theorem table_fits (w : p.Wave) (i j k : Fin 4) : Fits (p.table i j k) := by
  have l := fits_num (c := 1 / 2)
  have d := fits_num (c := 2)
  have H := w.height
  have Ht := w.heightT
  have Hr := w.heightR
  have A := w.shift
  have At := w.shiftT
  have Ar := w.shiftR
  have sm : Fits p.small := H.neg.exp.mul H.neg.exp
  have ct : Fits p.ct := (fits_far.mul (Ht.mul Hr)).add ((sm.mul fits_near).mul (At.mul Ar))
  have cr : Fits p.cr := l.mul ((fits_far.mul ((Ht.mul Ht).add (Hr.mul Hr))).add ((sm.mul fits_near).mul ((At.mul At).add (Ar.mul Ar))))
  have g := l.mul w.rate.neg.exp
  have s := g.mul sm
  have x := l.mul (sm.mul (fits_near.mul fits_near))
  have u := l.mul (Ht.add ct)
  have v := l.mul (Hr.add cr)
  have AA := A.mul A
  have s1 := (g.mul ((fits_far.mul fits_far).mul Ht)).add (s.mul ((d.mul (A.mul At)).add (AA.mul Ht).neg))
  have s2 := s.mul (At.add (A.mul Ht).neg)
  have s3 := (s.mul Ht).neg
  have s4 := ((g.mul ((d.mul fits_far).add ((fits_far.mul fits_far).mul Hr))).add (s.mul ((d.mul (A.mul Ar)).add (AA.mul Hr).neg))).neg
  have s5 := (s.mul (Ar.add (A.mul Hr).neg)).neg
  have s6 := s.mul Hr
  have l1 := (l.mul Ht).add (x.mul (A.mul At))
  have l2 := x.mul At
  have l3 := ((l.mul Hr).add fits_near).add (x.mul (A.mul Ar))
  have l4 := x.mul Ar
  have l5 := ((l.mul At).add (A.mul Ht).neg).add (x.mul (AA.mul At)).neg
  have l6 := l1.neg
  have l7 := (((l.mul Ar).add (A.mul Hr).neg).add (A.mul fits_near).neg).add (x.mul (AA.mul Ar)).neg
  have l8 := ((l.mul Hr).add (x.mul (A.mul Ar))).neg
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact fits_zero | exact u | exact v | exact s1 | exact s2 | exact s3 | exact s4 | exact s5 | exact s6 | exact l1 | exact l2 | exact l3 | exact l4 | exact l5 | exact l6 | exact l7 | exact l8

/-- The sum of the Ricci tensor, in numbers. -/
noncomputable def total (p : Parts) (j k : Fin 4) (t r : ℝ) : ℝ :=
  ∑ i, (![(p.table i j k).ft t r, (p.table i j k).fr t r, 0, 0] i - ![(p.table i j i).ft t r, (p.table i j i).fr t r, 0, 0] k
    + ∑ q, ((p.table i i q).f t r * (p.table q j k).f t r - (p.table i k q).f t r * (p.table q j i).f t r))

theorem ricci_total (w : p.Wave) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci p.metric j k x = total p j k (x 0) (x 1) := by
  have d : ∀ m i j k, part m (christoffel p.metric i j k) x = ![(p.table i j k).ft (x 0) (x 1), (p.table i j k).fr (x 0) (x 1), 0, 0] m := fun m i j k =>
    (part_congr (fun y hy => symbols w i j k y hy) m hx).trans (part_two (table_fits w i j k) m hx)
  rw [ricci, total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d, d]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by rw [symbols w _ _ _ x hx, symbols w _ _ _ x hx, symbols w _ _ _ x hx, symbols w _ _ _ x hx]

set_option linter.unusedSimpArgs false
theorem total_0_0 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 0 0 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_0_1 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 0 1 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_0_2 {t r : ℝ} : total p 0 2 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_0_3 {t r : ℝ} : total p 0 3 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_1_0 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 1 0 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_1_1 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 1 1 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_1_2 {t r : ℝ} : total p 1 2 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_1_3 {t r : ℝ} : total p 1 3 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_2_0 {t r : ℝ} : total p 2 0 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_2_1 {t r : ℝ} : total p 2 1 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_2_2 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 2 2 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_2_3 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 2 3 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_3_0 {t r : ℝ} : total p 3 0 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_3_1 {t r : ℝ} : total p 3 1 t r = 0 := by
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

theorem total_3_2 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 3 2 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

theorem total_3_3 (w : p.Wave) {t r : ℝ} (r0 : 0 < r) : total p 3 3 t r = 0 := by
  have r1 := r0.ne'
  have e1 := w.wave t r r0
  have e2 := w.turn t r r0
  simp only [total, Fin.sum_univ_four, table, Matrix.of_apply, Matrix.cons_val, zero_f, zero_ft, zero_fr, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  simp only [h, ht, hr, c, ct, cr, a, at', ar, small, add_f, add_ft, add_fr, neg_f, neg_ft, neg_fr, mul_f, mul_ft, mul_fr, num_f, num_ft, num_fr, far_f, far_ft, far_fr, near_f, near_ft, near_fr, exp_f, exp_ft, exp_fr, e1, e2]
  generalize Real.exp (-p.H t r) = x1
  generalize Real.exp (-p.γ t r) = x2
  field_simp
  ring

/-- **Einstein's equations in empty space, with both polarizations**: the Ricci tensor vanishes at every event away from the axis. -/
theorem empty (w : p.Wave) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci p.metric j k x = 0 := by
  rw [ricci_total w j k x hx]
  fin_cases j <;> fin_cases k
  · exact total_0_0 w hx
  · exact total_0_1 w hx
  · exact total_0_2
  · exact total_0_3
  · exact total_1_0 w hx
  · exact total_1_1 w hx
  · exact total_1_2
  · exact total_1_3
  · exact total_2_0
  · exact total_2_1
  · exact total_2_2 w hx
  · exact total_2_3 w hx
  · exact total_3_0
  · exact total_3_1
  · exact total_3_2 w hx
  · exact total_3_3 w hx

end Parts

#print axioms Swirl.Jet.zero_f
#print axioms Swirl.Jet.zero_ft
#print axioms Swirl.Jet.zero_fr
#print axioms Swirl.Jet.add_f
#print axioms Swirl.Jet.add_ft
#print axioms Swirl.Jet.add_fr
#print axioms Swirl.Jet.neg_f
#print axioms Swirl.Jet.neg_ft
#print axioms Swirl.Jet.neg_fr
#print axioms Swirl.Jet.mul_f
#print axioms Swirl.Jet.mul_ft
#print axioms Swirl.Jet.mul_fr
#print axioms Swirl.Jet.num_f
#print axioms Swirl.Jet.num_ft
#print axioms Swirl.Jet.num_fr
#print axioms Swirl.Jet.far_f
#print axioms Swirl.Jet.far_ft
#print axioms Swirl.Jet.far_fr
#print axioms Swirl.Jet.near_f
#print axioms Swirl.Jet.near_ft
#print axioms Swirl.Jet.near_fr
#print axioms Swirl.Jet.exp_f
#print axioms Swirl.Jet.exp_ft
#print axioms Swirl.Jet.exp_fr
#print axioms Swirl.Jet.fits_zero
#print axioms Swirl.Jet.fits_num
#print axioms Swirl.Jet.fits_far
#print axioms Swirl.Jet.fits_near
#print axioms Swirl.Jet.Fits.add
#print axioms Swirl.Jet.Fits.neg
#print axioms Swirl.Jet.Fits.mul
#print axioms Swirl.Jet.Fits.exp
#print axioms Swirl.Parts.metric_inv
#print axioms Swirl.Parts.part_grid
#print axioms Swirl.Parts.raw_christoffel
#print axioms Swirl.Parts.raw_zero
#print axioms Swirl.Parts.raw_one
#print axioms Swirl.Parts.raw_two
#print axioms Swirl.Parts.raw_three
#print axioms Swirl.Parts.symbols
#print axioms Swirl.Parts.table_fits
#print axioms Swirl.Parts.ricci_total
#print axioms Swirl.Parts.total_0_0
#print axioms Swirl.Parts.total_0_1
#print axioms Swirl.Parts.total_0_2
#print axioms Swirl.Parts.total_0_3
#print axioms Swirl.Parts.total_1_0
#print axioms Swirl.Parts.total_1_1
#print axioms Swirl.Parts.total_1_2
#print axioms Swirl.Parts.total_1_3
#print axioms Swirl.Parts.total_2_0
#print axioms Swirl.Parts.total_2_1
#print axioms Swirl.Parts.total_2_2
#print axioms Swirl.Parts.total_2_3
#print axioms Swirl.Parts.total_3_0
#print axioms Swirl.Parts.total_3_1
#print axioms Swirl.Parts.total_3_2
#print axioms Swirl.Parts.total_3_3
#print axioms Swirl.Parts.empty
end Swirl
