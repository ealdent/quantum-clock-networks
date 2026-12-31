# Uniform characteristic expansions on a compact band

Let a,b be continuous with b < a, and let r be the continuous positive weight. The discriminant q(t)=(1−at)(1−bt) equals one at zero. Compactness gives a common interval of positivity, even if some endpoints are negative. Band.row_exists constructs all three continuous rows there.

When 0 < b < a everywhere, choose U>0 with a ≤ U pointwise. Then b ≤ U and a−b ≤ 2U−U. Thus the absolute coefficients of the square root are bounded by those at (2U,U), and both rational expressions are bounded coefficientwise by the inverse-cube series there. Multiplication by r or r² costs at most its sup norm. Scalar absolute summability gives convergence in the norm of C(Ω,ℝ), and evaluating at each label identifies the sums.

Band.uniform_at works when 2U |t| < 1. Band.uniform supplies a neighborhood of zero. Band.rowD isolates the first row, and Band.root_sum supplies the literal continuous function. The bound on the common radius is sufficient and does not assert optimality or convergence at a root.

The underlying scalar proofs use the coefficient recurrence to show that (1−x)^(3/2) times the binomial series has derivative zero. Absolute Cauchy products give the rational expansions. Two termwise primitives with prescribed values at zero recover the square root, since its second derivative is −((a−b)/2)²/q^(3/2).
