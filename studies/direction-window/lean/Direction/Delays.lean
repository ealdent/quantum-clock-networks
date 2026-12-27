import Direction.Spectrum

-- ClockOddPowerTaylor.lean

/-!
Use the complex exponential Taylor remainder along a real ray. The little-o bound remains valid when the frequency is zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

def approx (a : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (m+1), ((a:ℂ)*Complex.I*t)^j / j.factorial

theorem remainder (a : ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => (spin (a*t) - approx a m t) / (t:ℂ)^m) (𝓝 0) (𝓝 0) := by
  let h (t : ℝ) := (a:ℂ)*Complex.I*t
  have p : Tendsto h (𝓝 0) (𝓝 0) := by
    have e : Continuous h := by unfold h;fun_prop
    simpa [h] using e.continuousAt (x:=0) |>.tendsto
  have b := (Complex.exp_sub_sum_range_succ_isLittleO_pow m).comp_tendsto p
  have z : (fun t : ℝ => spin (a*t) - approx a m t) =o[𝓝 0] fun t => (a*Complex.I)^m * (t:ℂ)^m := by
    have g (t : ℝ) : spin (a*t) = Complex.exp (h t) := by
      rw [spin,rotation,mul_one,Complex.ofReal_mul]
      unfold h
      ring_nf
    simpa only [Function.comp_def,g,h,approx,mul_pow] using b
  exact (z.of_const_mul_right).tendsto_div_nhds_zero

def polynomial (p f : X → ℝ) (m : ℕ) (t : ℝ) :=
  ∑ i, (p i : ℂ) * approx (f i) m t

theorem error (p f : X → ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => (OddLag.wave p f t - polynomial p f m t) / (t:ℂ)^m) (𝓝 0) (𝓝 0) := by
  have e (i : X) (_ : i ∈ univ) :
      Tendsto (fun t : ℝ => (p i:ℂ) * ((spin (f i*t) - approx (f i) m t) / (t:ℂ)^m))
        (𝓝 0) (𝓝 0) := by
    simpa using (remainder (f i) m).const_mul (p i:ℂ)
  simpa only [OddLag.wave,polynomial,← sum_sub_distrib,sum_div,← mul_div_assoc,mul_sub,
    sum_const_zero] using tendsto_finset_sum univ e

end ClockNetwork.OddPower
end

-- ClockOddPowerTerms.lean

/-!
Regroup the finite expansion by moments. Even orders drop out of the imaginary part. Each odd term carries the sign from the corresponding power of i.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

def term (p f : X → ℝ) (t : ℝ) (j : ℕ) : ℂ :=
  ((OddLag.moment p f j * t^j / j.factorial : ℝ) : ℂ) * Complex.I^j

def scale (p f : X → ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k * OddLag.moment p f (2*k+1) / (2*k+1).factorial

theorem terms (p f : X → ℝ) (m : ℕ) (t : ℝ) :
    polynomial p f m t = ∑ j ∈ Finset.range (m+1), term p f t j := by
  simp only [polynomial,approx,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [term,OddLag.moment,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_sum,sum_mul,sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow]
  ring

theorem even (p f : X → ℝ) (t : ℝ) (k : ℕ) : (term p f t (2*k)).im = 0 := by
  rw [term,pow_mul Complex.I,Complex.I_sq,← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_im]

theorem odd (p f : X → ℝ) (t : ℝ) (k : ℕ) :
    (term p f t (2*k+1)).im = scale p f k * t^(2*k+1) := by
  rw [term,pow_succ Complex.I,pow_mul Complex.I,Complex.I_sq,← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← mul_assoc,← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,scale]
  ring

end ClockNetwork.OddPower
end

-- ClockOddPowerLeading.lean

/-!
Extract the leading imaginary coefficient, retaining a rigorous little-o remainder for arbitrary finite weights and levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

theorem vanished (h : First p f k) (b : n < 2*k+1) (t : ℝ) : (term p f t n).im = 0 := by
  rcases Nat.even_or_odd n with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul,even]
  rw [odd,scale,h.vanish _ (by omega),mul_zero,zero_div,zero_mul]

theorem imaginary (h : First p f k) (t : ℝ) :
    (polynomial p f (2*k+1) t).im = scale p f k * t^(2*k+1) := by
  rw [terms,Complex.im_sum,sum_range_succ,odd,sum_eq_zero (fun j b =>
    vanished h (mem_range.mp b) t),zero_add]

theorem real_den (z : ℂ) (r : ℝ) : (z/(r:ℂ)).im = z.im/r := by
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,div_eq_mul_inv]

theorem leading (h : First p f k) :
    Tendsto (fun t : ℝ => (OddLag.wave p f t).im / t^(2*k+1)) (𝓝[>] 0) (𝓝 (scale p f k)) := by
  have e := (Complex.continuous_im.tendsto _).comp (error p f (2*k+1))
  simp only [Function.comp_def,Complex.zero_im,← Complex.ofReal_pow,real_den,
    Complex.sub_im,imaginary h] at e
  have b := (e.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).add_const (scale p f k)
  rw [zero_add] at b
  refine b.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t p
  have u : 0 < t := p
  field_simp
  ring

end ClockNetwork.OddPower
end

-- ClockOddPowerRescale.lean

/-!
Rescale the short-time limit by any fixed real date, including zero and negative offsets. All real parts tend to one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

theorem positive_map (h : 0 < a) :
    Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).const_mul a
  filter_upwards [self_mem_nhdsWithin] with t e
  exact mul_pos h e

theorem positive_scale (h : First p f k) (b : 0 < a) :
    Tendsto (fun t : ℝ => (OddLag.wave p f (a*t)).im / t^(2*k+1)) (𝓝[>] 0)
      (𝓝 (scale p f k * a^(2*k+1))) := by
  have e := ((leading h).comp (positive_map b)).mul_const (a^(2*k+1))
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t w
  have u : 0 < t := w
  simp only [Function.comp_apply]
  field_simp
  rw [mul_pow,mul_assoc]

theorem rescale (h : First p f k) (n : ∑ i, p i = 1) (a : ℝ) :
    Tendsto (fun t : ℝ => (OddLag.wave p f (a*t)).im / t^(2*k+1)) (𝓝[>] 0)
      (𝓝 (scale p f k * a^(2*k+1))) := by
  rcases lt_trichotomy a 0 with b|rfl|b
  · have e := (positive_scale h (neg_pos.mpr b)).neg
    simpa only [neg_mul,OddLag.negative,Complex.conj_im,neg_div,neg_neg,pow_succ _ (2*k),
      pow_mul,neg_sq,mul_neg] using e
  · simp only [zero_mul,OddLag.zero n,Complex.one_im,zero_div,zero_pow (Nat.succ_ne_zero _),
      mul_zero]
    exact tendsto_const_nhds
  exact positive_scale h b

theorem wave_limit (f : X → ℝ) (n : ∑ i, p i = 1) (a : ℝ) :
    Tendsto (fun t : ℝ => OddLag.wave p f (a*t)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun t : ℝ => OddLag.wave p f (a*t)) :=
    (OddLag.continuous p f).comp (continuous_const.mul continuous_id)
  simpa [OddLag.zero n] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

end ClockNetwork.OddPower
end

-- ClockOddPowerProduct.lean

/-!
Leading imaginary coefficients add for products with unit constant term. This gives the first possible response of any permutation experiment, including degenerate date lists.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

structure Signal (m : ℕ) (A : ℝ → ℂ) (a : ℝ) : Prop where
  start : Tendsto A (𝓝[>] 0) (𝓝 1)
  value : Tendsto (fun t : ℝ => (A t).im / t^m) (𝓝[>] 0) (𝓝 a)

theorem one (m : ℕ) : Signal m (fun _ => 1) 0 := by
  exact ⟨tendsto_const_nhds,by simp⟩

theorem term_signal (h : First p f k) (w : ∑ i, p i = 1) (a : ℝ) :
    Signal (2*k+1) (fun t => OddLag.wave p f (a*t)) (scale p f k * a^(2*k+1)) :=
  ⟨wave_limit f w a,rescale h w a⟩

theorem re (h : Signal m A a) : Tendsto (fun t => (A t).re) (𝓝[>] 0) (𝓝 1) :=
  (Complex.continuous_re.tendsto _).comp h.start

theorem mul (h : Signal m A a) (g : Signal m B b) :
    Signal m (fun t => A t * B t) (a+b) := by
  refine ⟨by simpa using h.start.mul g.start,?_⟩
  have e := (h.value.mul (re g)).add ((re h).mul g.value)
  simp only [mul_one,one_mul] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [Complex.mul_im]
  ring

theorem conjugate (h : Signal m A a) : Signal m (fun t => conj (A t)) (-a) := by
  refine ⟨?_,?_⟩
  · simpa [Function.comp_def] using (continuous_star.continuousAt.tendsto.comp h.start)
  simpa only [Complex.conj_im,neg_div] using h.value.neg

omit [Fintype I] in
theorem product (s : Finset I) (F : I → ℝ → ℂ) (c : I → ℝ) (h : ∀ i, Signal m (F i) (c i)) :
    Signal m (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,sum_empty] using one m
  | @insert i s p ih =>
    simp only [prod_insert p,sum_insert p]
    exact mul (h i) ih

end ClockNetwork.OddPower
end

-- ClockOddPowerCalendar.lean

/-!
On any list of real offsets the mean energy drops out of each permutation product. The imaginary part at short delays has a coefficient determined by a sum of odd powers of oriented gaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

def dates (d : I → ℝ) (t : ℝ) (i : I) := d i*t

def cycle (C : Model U) (x : X → ℂ) (d : I → ℝ) (σ : Equiv.Perm I) (t : ℝ) :=
  loopValue σ (ShellSign.list C x (dates d t))

def factor (m : ℕ) (d : I → ℝ) (σ : Equiv.Perm I) :=
  ∑ i, (d i-d (σ i))^m

theorem erase (p f : X → ℝ) (d : I → ℝ) (σ : Equiv.Perm I) :
    ∏ i, OddLag.phase p f (d i-d (σ i)) = 1 := by
  have e : ∏ i, conj (OddLag.phase p f (d (σ i))) = ∏ i, conj (OddLag.phase p f (d i)) :=
    Equiv.prod_comp σ (fun i => conj (OddLag.phase p f (d i)))
  simp only [OddLag.increment,prod_mul_distrib,e]
  rw [← prod_mul_distrib]
  simp [← Complex.normSq_eq_conj_mul_self,OddLag.unit_phase]

theorem centered (C : Model U) (x : X → ℂ) (d : I → ℝ) (σ : Equiv.Perm I) (t : ℝ) :
    cycle C x d σ t = ∏ i, OddLag.wave (OddLag.weight C x)
      (center (OddLag.weight C x) C.F) ((d i-d (σ i))*t) := by
  unfold cycle loopValue
  simp only [OddLag.dates,OddLag.centered_wave _ C.F,prod_mul_distrib,erase,one_mul,dates,
    sub_mul]

theorem response (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k)
    (d : I → ℝ) (σ : Equiv.Perm I) :
    Signal (2*k+1) (cycle C x d σ)
      (scale (OddLag.weight C x) (center (OddLag.weight C x) C.F) k * factor (2*k+1) d σ) := by
  rw [show cycle C x d σ = _ from funext (centered C x d σ),factor,mul_sum]
  exact product _ _ _ (fun i => term_signal h (OddLag.normalized C e) (d i-d (σ i)))

theorem reverse (C : Model U) (x : X → ℂ) (d : I → ℝ) (σ : Equiv.Perm I) (t : ℝ) :
    loopValue σ (ShellSign.list C x (-(dates d t))) = conj (cycle C x d σ t) := by
  simp only [cycle,loopValue,OddLag.dates,Pi.neg_apply,map_prod]
  apply prod_congr rfl
  intro i _
  rw [neg_sub_neg,← neg_sub,OddLag.negative]

end ClockNetwork.OddPower
end

-- ClockOddPowerTriangle.lean

/-!
Three strictly increasing offsets have a nonzero factor at every odd order above one. The return gap has the opposite orientation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

def three (u v : ℝ) : Fin 3 → ℝ := ![0,u,u+v]
def turn : Equiv.Perm (Fin 3) := (finRotate 3).symm
def triangle (p f : X → ℝ) (u v t : ℝ) :=
  OddLag.wave p f (u*t) * OddLag.wave p f (v*t) * conj (OddLag.wave p f ((u+v)*t))

theorem triple (C : Model U) (x : X → ℂ) (u v t : ℝ) :
    cycle C x (three u v) turn t = triangle (OddLag.weight C x) C.F u v t := by
  simp only [cycle,loopValue,Fin.prod_univ_three,OddLag.dates,dates,show turn 0=2 by decide,
    show turn 1=0 by decide,show turn 2=1 by decide,show three u v 0 = 0 by rfl,
    show three u v 1 = u by rfl,show three u v 2 = u+v by rfl,zero_mul,zero_sub,OddLag.negative,sub_zero]
  rw [add_mul,add_sub_cancel_left,triangle,add_mul]
  ring

theorem gaps (k : ℕ) (u v : ℝ) :
    factor (2*k+1) (three u v) turn = u^(2*k+1)+v^(2*k+1)-(u+v)^(2*k+1) := by
  simp only [factor,Fin.sum_univ_three,show turn 0=2 by decide,show turn 1=0 by decide,
    show turn 2=1 by decide,show three u v 0 = 0 by rfl,
    show three u v 1 = u by rfl,show three u v 2 = u+v by rfl,
    zero_sub,sub_zero,add_sub_cancel_left,pow_succ _ (2*k),pow_mul,neg_sq]
  ring

theorem strict (b : 1 ≤ k) (r : 0 < u) (s : 0 < v) :
    u^(2*k+1)+v^(2*k+1) < (u+v)^(2*k+1) := by
  have a := pow_lt_pow_left₀ (lt_add_of_pos_right u s) r.le (show 2*k ≠ 0 by omega)
  have c := pow_lt_pow_left₀ (lt_add_of_pos_left v r) s.le (show 2*k ≠ 0 by omega)
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_lt_add (mul_lt_mul_of_pos_right a r) (mul_lt_mul_of_pos_right c s)

theorem triangle_limit (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k) (u v : ℝ) :
    Signal (2*k+1) (triangle (OddLag.weight C x) C.F u v)
      (scale (OddLag.weight C x) (center (OddLag.weight C x) C.F) k *
        (u^(2*k+1)+v^(2*k+1)-(u+v)^(2*k+1))) := by
  rw [← gaps,← funext (triple C x u v)]
  exact response e h _ _

end ClockNetwork.OddPower
end

-- ClockOddPowerCriterion.lean

/-!
A stationary pair admits a direction measurement on some real calendar exactly when its occupied energies are asymmetric about their mean. Every fixed positive ratio of two gaps then works at sufficiently small scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

theorem live (h : First p f k) : scale p f k ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h.nonzero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem nonreal (h : Signal m A a) (b : a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), A t ≠ conj (A t) := by
  filter_upwards [h.value.eventually_ne b] with t w
  intro r
  have j := congrArg Complex.im r
  rw [Complex.conj_im] at j
  exact w (by rw [show (A t).im=0 by linarith,zero_div])

theorem sufficiently_small (e : dot x x = 1) (h : ¬ Balanced C x) (r : 0 < u) (s : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates (three u v) t)
      (-(dates (three u v) t)) := by
  obtain ⟨k,w⟩ := OddLag.first.mp h
  have b := (OddLag.range w (OddLag.centered C.F (OddLag.normalized C e))).1
  have g := nonreal (triangle_limit e w u v)
    (mul_ne_zero (live w) (sub_ne_zero.mpr (strict b r s).ne))
  filter_upwards [g] with t j
  rw [ShellSign.products C e]
  refine ⟨turn,?_⟩
  rw [reverse]
  change cycle C x (three u v) turn t ≠ conj (cycle C x (three u v) turn t)
  rw [triple]
  exact j

theorem three_iff (C : Model U) (e : dot x x = 1) (r : 0 < u) (s : 0 < v) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates (three u v) t)
      (-(dates (three u v) t))) ↔ ¬ Balanced C x := by
  constructor
  · intro h g
    obtain ⟨t,j⟩ := h.exists
    exact OddLag.silent g e _ j
  exact fun h => sufficiently_small e h r s

theorem classification (C : Model U) (e : dot x x = 1) :
    (∃ (I : Type) (_ : Fintype I) (d : I → ℝ), ShellSign.Detectable C x d (-d)) ↔
      ¬ Balanced C x := by
  constructor
  · rintro ⟨I,_,d,r⟩ g
    exact OddLag.silent g e d r
  intro h
  obtain ⟨t,j⟩ := (sufficiently_small e h zero_lt_one zero_lt_one).exists
  exact ⟨Fin 3,inferInstance,_,j⟩

end ClockNetwork.OddPower
end

-- ClockOddPowerTwo.lean

/-!
Repeating one or two dates can never give a uniform advantage. Even if their overlap vanishes, a single relative column phase aligns the two Gram matrices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

theorem rotate (z : ℂ) : ∃ c, Complex.normSq c = 1 ∧ z = c * conj z := by
  by_cases h : z=0
  · exact ⟨1,by simp,by simp [h]⟩
  refine ⟨z / conj z,?_,(div_mul_cancel₀ z (by simpa using h)).symm⟩
  rw [Complex.normSq_div,Complex.normSq_conj,div_self (Complex.normSq_pos.mpr h).ne']

theorem two (C : Model U) (e : dot x x = 1) (a b : ℝ) (l : ∀ i, d i=a ∨ d i=b) :
    ¬ ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.detectable C e]
  obtain ⟨c,h,w⟩ := rotate (OddLag.wave (OddLag.weight C x) C.F (b-a))
  let g := fun i => if d i = a then (1 : ℂ) else c
  apply RayFrame.excludes
  apply RayFrame.align (c:=g)
  constructor
  · intro i
    unfold g
    split <;> simp [h]
  intro i j
  rw [OddLag.dates,OddLag.dates,Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
  unfold g
  by_cases s : d i=a
  · rw [if_pos s,s]
    by_cases r : d j=a
    · rw [if_pos r,r,map_one,mul_one,one_mul]
    rw [if_neg r,(l j).resolve_left r,map_one,one_mul,← neg_sub b a,OddLag.negative]
    exact w
  rw [if_neg s,(l i).resolve_left s]
  by_cases r : d j=a
  · rw [if_pos r,r,mul_one,← neg_sub (b) (a),OddLag.negative]
    simpa only [map_mul,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) w
  rw [if_neg r,(l j).resolve_left r,← Complex.normSq_eq_conj_mul_self,h,Complex.ofReal_one,
    one_mul]

def Ordered (d : I → ℝ) := ∃ i j k, d i < d j ∧ d j < d k

theorem required (e : dot x x = 1) (h : ShellSign.Detectable C x d (-d)) : Ordered d := by
  by_contra b
  by_cases w : ∃ i j, d i < d j
  · obtain ⟨i,j,r⟩ := w
    refine two C e (d i) (d j) ?_ h
    intro z
    rcases lt_trichotomy (d z) (d i) with t|t|t
    · exact (b ⟨z,i,j,t,r⟩).elim
    · exact Or.inl t
    rcases lt_trichotomy (d z) (d j) with a|a|a
    · exact (b ⟨i,z,j,t,a⟩).elim
    · exact Or.inr a
    exact (b ⟨i,j,z,r,a⟩).elim
  push_neg at w
  rcases isEmpty_or_nonempty I with r|r
  · exact two C e 0 0 (fun i => isEmptyElim i) h
  obtain ⟨i⟩ := r
  exact two C e (d i) 0 (fun j => Or.inl (le_antisymm (w i j) (w j i))) h

end ClockNetwork.OddPower
end

-- ClockOddPowerList.lean

/-!
The minimum number of distinct real dates is three whenever the distribution is asymmetric. On any finite list, contraction of all delays works exactly under this condition and the presence of three distinct offsets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

theorem origin (C : Model U) (e : dot x x = 1) (d : I → ℝ) (a : ℝ) :
    ShellSign.Detectable C x (fun i => d i-a) (-(fun i => d i-a)) ↔
    ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.products C e,ShellSign.products C e]
  simp only [loopValue,OddLag.dates,Pi.neg_apply,neg_sub_neg,sub_sub_sub_cancel_right]

theorem select {J : Type} [Fintype J] (e : dot x x = 1) (r : J → I)
    (h : ShellSign.Detectable C x (d ∘ r) (-(d ∘ r))) :
    ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.detectable C e] at h ⊢
  apply (criterion (ShellSign.prepared C e _) (ShellSign.prepared C e _)).mpr
  rintro ⟨W,w,v⟩
  exact RayFrame.excludes (f:=ShellSign.list C x (d ∘ r)) (g:=ShellSign.list C x (-(d ∘ r)))
    ⟨W,w,fun j => v (r j)⟩ h

theorem any_list (e : dot x x = 1) (a : ¬ Balanced C x) (h : Ordered d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates d t) (-(dates d t)) := by
  obtain ⟨i,j,l,r,s⟩ := h
  let y : Fin 3 → I := ![i,j,l]
  filter_upwards [sufficiently_small e a (sub_pos.mpr r) (sub_pos.mpr s)] with t w
  apply select e y
  apply (origin C e _ (d i*t)).mp
  have m : (fun z => (dates d t ∘ y) z - d i*t) = dates (three (d j-d i) (d l-d j)) t := by
    funext z
    fin_cases z <;> simp [dates,y,three] <;> ring
  rw [m]
  exact w

theorem fixed (C : Model U) (e : dot x x = 1) (d : I → ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates d t) (-(dates d t))) ↔
      ¬ Balanced C x ∧ Ordered d := by
  constructor
  · intro h
    obtain ⟨t,r,b⟩ := (h.and self_mem_nhdsWithin).exists
    refine ⟨fun w => OddLag.silent w e _ r,?_⟩
    obtain ⟨i,j,l,u,v⟩ := required e r
    have z : 0 < t := b
    exact ⟨i,j,l,(mul_lt_mul_iff_left₀ z).mp u,(mul_lt_mul_iff_left₀ z).mp v⟩
  exact fun w => any_list e w.1 w.2

end ClockNetwork.OddPower
end
