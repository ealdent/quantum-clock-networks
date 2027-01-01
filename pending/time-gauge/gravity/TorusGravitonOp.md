# Paired traveling-wave matrix units on the vacuum clock

Import `TorusGravitonOp` and work in `ADM.Quantum.Osgood.Pair`.
For every real coefficient `k`, the exact vacuum path satisfies `Approx k T`
when the symbol estimate `hs` and scaled spectator estimate `he` below hold.
The proof uses the existing physical propagator for the derivative, unit norm
and vacuum initial condition.

```lean
exact vacuumEntries_approx (i:=i) (k:=k) (T:=T) (β:=β) (ρ:=ρ)
  (window:=window) (C:=C) hs he
```

## Interface

```lean
variable {s c a k T : ℝ} {u : Atlas s c} {window : Window u a}
  {i : Site} {β : ℝ → ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem vacuumEntries_approx {C : ℝ → ℝ → Probe AllMode}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      (∀ z, 0 ≤ (C h t).value z) ∧
      (∀ z w, (C h t).value (Function.update z (left i) w) = (C h t).value z) ∧
      (∀ z w, (C h t).value (Function.update z (right i) w) = (C h t).value z) ∧
      (∀ z, |(clockK (β h) ρ window t).value z - (clockK (β h) ρ window t).value (erase i z) -
        (β h).hbar * form k t (z (left i)) (z (right i))| ≤
        (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) * (C h t).value z))
    (he : UniformZero (𝓝[>] (0:ℝ)) T (fun h t =>
      expect (C h t).op (fockPath (β h) ρ window vacuum t) / (β h).hbar)) :
    Approx k T (vacuumEntries i β ρ window)
```

The spectator probe must be invariant under changing either traveling label
to any complex value, keeping all other labels fixed. The frame family may
have a Planck constant different from the parameter `h` indexing it. The
conclusion gives a bound by one, the initial entry
`if n = 0 ∧ m = 0 then 1 else 0`, and a residual tending to zero uniformly
for `|t| ≤ T` at each fixed `n,m`. It makes no assertion of uniformity over
all occupations. Establishing the two model estimates and solving the
limiting ODE are separate steps.

## Operator and estimate

`E i n m` is the product of the two one-slot matrix units
`Fluct.E (left i) n m` and `Fluct.E (right i) n m`. On the occupation
basis it replaces the pair `(m,m)` by `(n,n)` and keeps all other labels.
It annihilates every other input pair, including unequal occupations.
The matched changes cancel in the signed momentum. This works on arbitrary
neutral states, including those in which several sites share the momentum
balance.

- `E_adjoint`, `E_norm_eq_one` and `E_mul` give the usual matrix-unit
  relations. `E_commute` covers distinct sites, and `E_preserves_neutral`
  gives the restriction to the physical sector.
- `formImage_eq` evaluates the anti-Wick quadratic after applying the
  matrix unit. Writing `E(n,m)` for this unit at one site, the result is
  `A(k,t)(2n+2) E(n,m) + B(k,t)((n+1) E(n+1,m) + n E(n−1,m))`.
  The two creation factors multiply to `n+1`, and the lowering term
  vanishes at zero. `formImage_rhs` proves the commutator identity with
  exactly the signs and coefficients of `Pair.rhs`. The integral is
  justified on the image of the matrix unit, with no unbounded multiplier
  applied to a general input.
- `E_weighted` moves each coordinate power separately onto the fixed
  output vector. It needs no occupation moment of the input. Each shifted
  vector costs at most the original spectator expectation by
  `block_expect_le`. The erased symbol commutes exactly with `E`.
- `unitEntry_deriv_bound` bounds the residual by
  `unitCost n m * (expect C.op (v t) / hbar)`, where
  `unitCost n m = (1 + 2 * Fluct.rise n 4) + (1 + 2 * Fluct.rise m 4)`.
  `unitEntry_approx` applies the estimate to a general family of
  Schrödinger paths. `vacuumEntries_approx` specializes it to the
  physical vacuum.

## Verification

All ten modules compiled serially with Lean 4.24.0 on 30 December 2026
against the supplied cache. The only external imports are
`TorusGravitonBase` and `TorusFluctUnitVacuum`. The 42 public theorems
each have a matching `#print axioms` report listing only `propext`,
`Classical.choice` and `Quot.sound`. This was an incremental check of
these modules. The cached dependencies were left unchanged.
