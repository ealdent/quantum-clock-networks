# Does the first correction to Schrödinger's equation grow without end?

27 December 2026 · Research notes · Unreviewed, with Lean checks

**No, not for the amplitude of a wave. The logarithm that papers on inflation find in this correction appears because they use another variable, the amplitude times the size of the universe, and drop terms that are as large as those they keep. In the amplitude itself the correction stops for every start. For the usual start it is exactly −3/4 at all times.** The papers read for this study leave the logarithm open. One of them says that it "jeopardizes the validity of perturbation theory" ([arXiv:2011.06426](https://arxiv.org/abs/2011.06426)).

- **Why this matters for time.** Time in these studies comes out of the constraint as a first approximation, with corrections. If the first correction grew without end, the approximation would fail at late times, and Schrödinger's equation with it.
- **What is proved.** In the usual variable the correction grows like $-2\log(-\eta)$ for every start. In the amplitude it has a limit for every start. The two calculations differ in one place only, the energy that is squared.
- **Many waves.** The square of the energy ties all waves to each other. The papers drop these ties and say that a thorough treatment is missing. For waves that meet only through the expansion, here is one. In the first correction each wave changes as if it were alone, and the strengths of two waves vary together by an amount with a simple formula. Three waves are tied only from the second order on. All ties together are finite and very small.
- **All orders, with the further terms of general relativity.** For a homogeneous space with three dimensions, the constraint allows one logarithm of the size only, and it is the time of the matter. No correction contains one, at any order. In four dimensions there would be one.
- **What this is not.** The value −3/4 is not a prediction for the sky. General relativity has more terms of the same order, and they change this number. They do not bring a logarithm back.

This holds within a model. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The question

During inflation the universe expands at a constant rate $H_0$, driven by the energy of empty space. A wave with wave number $k$ is stretched, and at late times its amplitude $h$ stops changing. What is left are the seeds of galaxies in the usual account.

The constraint for the size $a=e^\alpha$ and one wave is

$$\Bigl[-\frac\kappa2p_\alpha^2+U(\alpha)+\text{energy of the wave}\Bigr]\Psi=0,$$

up to factors that depend on the size. The small number $\kappa$ measures the strength of gravity. For $\kappa\to0$ this gives Schrödinger's equation for the wave, with the conformal time $\eta=-1/(H_0a)$, which goes from $-\infty$ up to zero. The next order adds one term:

$$i\,\partial_\eta\psi=E\,\psi-\kappa\,\frac{H_0^2\eta^4}{2}\,E^2\,\psi .$$

$E$ is the energy of the wave. **The new term is the square of that energy.** It is there because the size is a quantum variable too and reacts to the wave. The question is what it does to the mean square of $h$ as $\eta\to0$.

## Where the logarithm comes from

Most papers do not use $h$. They use $v=ah$, for which the wave is a spring of changing strength:

$$E_v=\tfrac12\bigl(p_v^2+(k^2-2/\eta^2)\,v^2\bigr).$$

For a given history of the size this is only another way to write the same thing. **For a quantum size it is not.** The size is now part of the variable, so its momentum changes with it. With $v$ in place of $h$, $p_\alpha$ becomes $p_\alpha+v\,p_v$ plus a term with $v^2$. The square of this has terms of fourth order in the wave. They have the same factor $\kappa$ as $E^2$, which is also of fourth order. The usual calculation keeps $E_v^2$ and drops the others. The authors say that the terms that they neglect "include terms of quartic order", and the first of the papers with this variable notes that a "more fundamental quantization" has to "complete" the change of variables for the background as well ([arXiv:1511.05545](https://arxiv.org/abs/1511.05545)).

With all terms kept, what is squared is the energy of the wave itself:

$$E_h=\tfrac12\Bigl(\eta^2H_0^2\,p_h^2+\frac{k^2}{\eta^2H_0^2}\,h^2\Bigr).$$

For the bell-shaped state of the wave the two are different ([Calm](Calm.lean) `differs`). The part of $E_v$ with $v^2$ is that of $E_h$ times $-1/\eta^2$, which grows without end at late times. Its square brings in the logarithm.

## The results

The state is a bell-shaped curve with a small correction of second and fourth order in the wave, as in the papers. The units are $k=1$ and $H_0=1$. The correction to the mean square of the wave is given relative to its uncorrected value, in units of $\kappa H_0^2/k^3$.

> **The usual variable.** For any solution of the usual equations, correction $+\,2\log(-\eta)$ has a limit as $\eta\to0$. So the correction itself has no bound, whatever it is at the start ([Logarithm](Logarithm.lean) `grows`, `no_bound`).

> **The amplitude.** For any solution of the equations for the amplitude, the correction has a limit ([Calm](Calm.lean) `stops`).

> **The variable is not to blame if nothing is dropped.** If the energy of the wave itself is squared, the equations in $v$ are those in $h$ in other letters, and the correction is the same number at every time (`same`).

> **The usual start.** One solution does not swing in the far past. It can be written out, and its correction is exactly $-\tfrac34$ at every time (`explicit`, `steady`).

| Size since the start | Usual variable, three starts | Amplitude, three starts |
|---|---|---|
| 10 | 4.91, 3.26, 7.27 | 0.867, −0.786, 3.232 |
| 100 | 9.55, 7.89, 11.91 | 0.868, −0.784, 3.232 |
| 1000 | 14.15, 12.50, 16.52 | 0.868, −0.784, 3.232 |
| 10000 | 18.76, 17.10, 21.12 | 0.868, −0.784, 3.232 |

The numbers are from [check.py](check.py). It also derives both sets of equations in exact arithmetic and confirms that the formula in print solves the usual ones. So the calculation in print is right for its equations. What fails is the step before them.

## Many waves at once

With several waves the energy is a sum, $E=\sum_jE_j$, and $E^2$ contains $2E_iE_j$ for every pair. The 2021 paper leaves these terms out under the name random phase approximation and says that "a thorough treatment of the random phase approximation for the master WDW equation (65) is lacking in the literature". This section gives one for free waves. They do not act on each other directly, but they share the size of the universe.

**How many waves are tied at which order.** Take out what the background does. The logarithm of the rest of the state is a sum of terms of the orders $\kappa^0,\kappa^1,\kappa^2,\dots$ At the order zero the state is a product with one factor for each wave.

> **The order $n$ ties at most $n+1$ waves.** In the whole constraint, at every order and every later size, and for any number of waves, each term of the order $n$ has the amplitudes of at most $n+1$ different waves, if this holds at the start ([Ties](Ties.lean) `at_most`). So the first correction is a sum of functions of one wave and of two waves. Three waves are tied at the second order at the earliest.

The reason is that the kinetic term can join two groups of waves only at a wave that is in both (`form_ties`), and the reaction of the size joins two separate groups at the cost of one more $\kappa$. [ties.py](ties.py) follows three waves through the whole constraint up to the second order. It finds that the limit is reached: the second order does tie three waves.

**The first order, one wave.**

> **Other waves act on one wave only through their mean energy.** Let the waves start without ties. Take any quantity $X$ of one wave, and let $R$ be the energy of all the others. To first order, the terms with $R$ change the mean of $X$ exactly as much as if $R$ were the number $\langle R\rangle$ ([Between](Between.lean) `through_mean`).

> **As if alone.** If the mean energies are counted with the background, the other waves have no effect on a single wave, however many there are (`as_if_alone`).

> **Any start.** If the waves are tied at the start, exactly one more term appears. It is the amount by which the change of $X$ under the energy of its own wave and the energy $R$ of the others vary together (`any_start`).

So for one wave at a time, leaving these terms out is exact in the first order, provided that the waves start without ties and that the mean energies are treated in this way. It is not exact for comparing two waves.

**The first order, two waves.**

> **Two waves end up tied.** For the start without swings, and for wave numbers $a$ and $b$ in units of $k$, the squares of the two amplitudes vary together. Relative to the product of their mean values, and in units of $\kappa H_0^2$, the amount at late times is
> $$\frac{a^2+3ab+b^2}{2ab\,(a+b)^3}>0$$
> (`tie_is`, `tie_ends`). For any other start the tie also stops (`tie_stops`).

The reason is that all waves share one clock. The size of the universe reacts to the energy of each, and so a strong wave comes with other strong waves. No paper read here gives this amount. As with −3/4, it is not a prediction, because terms of the same order are missing.

**All ties together.** A real field has infinitely many waves, so many small ties could add up to something large. They do not. The part of the state that is not a product has as its weight one sixteenth of the squares of these amounts, summed over all pairs. In a box with side $L$ the waves are counted with $L^3d^3k/(2\pi)^3$, and $\kappa$ stands for $\kappa/L^3$, so the size of the box drops out. The sum over the second wave is finite and equals $\frac{41}{120}$ (`total`), which leaves

$$\frac{41}{15360\,\pi^4}\,(\kappa H_0^2)^2\approx2.7\times10^{-5}\,(\kappa H_0^2)^2$$

for every factor $e$ in the wavelength of the first wave, and for each pair of kinds of waves. It counts the waves that have been stretched beyond the horizon. With $\kappa H_0^2$ at $10^{-10}$ or below, 60 such factors and two kinds of waves, the state differs from a product by a weight below $10^{-22}$. So the random phase approximation is not exact, but it is very good for the state as a whole.

**Without an expansion.** Two studies bound all these effects together, to all orders and for ever, also when new waves keep coming in. For waves with a limit on their energy this is the [capped](../capped/README.md) study. For real gravitational waves, which can hold any number of quanta, it is the [unlimited](../unlimited/README.md) study. There wave $j$ leaves its own quiet state by at most a constant times $S_j^{-11/24}$, where $S_j^2$ is the volume at which it comes in, whatever the other waves do.

**The mean energy of the wave itself.** If it is also counted with the background, as in the studies with infinitely many waves, the correction to the mean square is exactly $-\tfrac12$ at all times in place of $-\tfrac34$ (`counted`). The papers do not do this.

## Every order, with the further terms of general relativity

The first correction above is for a free wave. General relativity adds terms of third, fourth and all higher orders in $h$. They are as large as the correction, so one of them could bring the logarithm back. For homogeneous spaces this can be decided for all orders together.

Let $h$ now stand for all numbers that give the shape of space, and let the size be $a$. The constraint of general relativity for a homogeneous space with $n$ dimensions, with empty space that has energy, and with matter at rest, has the form

$$\bigl[\,i\kappa\,(\theta^2S+p\,\theta S-\Delta S)-(\theta S)^2+\Gamma(S,S)\bigr]+n^2b^2a^{2n}+n\,b\,\varepsilon\,a^n+F(a,h)=0,\qquad \Psi=e^{iS/\kappa},\quad\theta=a\,\partial_a .$$

Here $\Delta$ is the kinetic term of the shape and $\Gamma$ the form that belongs to it, both with any dependence on $h$. The number $p$ is for the order of the factors, $b$ for the energy of empty space and $\varepsilon$ for that of the matter. $F$ has the energy of curved space, $a^{2n-2}U(h)$ with any function $U$, and may have radiation. Nothing is assumed to be small. Write $S$ as a series in powers of $a$ whose coefficients are functions of $h$ and may contain any powers of $\log a$.

> **One logarithm, and it is the time.** Let the number of dimensions of space be odd. In every solution with the background $b\,a^n$, the only logarithm is $\kappa c\log a$ with
> $$2\kappa c=\varepsilon+i\kappa\,(n+p).$$
> The part with $\varepsilon$ is the energy of the matter times its time. The other part is the usual factor in front of the wave. No other coefficient contains $\log a$, at any power of the size and at any order in $\kappa$ ([Orders](Orders.lean) `only_time`, `no_logarithm`).

> **What grows is a phase.** In three dimensions there is exactly one more term that grows. It is $a\,U(h)$ times a real number, so it drops out of all probabilities for the shape (`three`).

> **Any late state is possible.** For every function $T_0(h)$ there is exactly one such series that ends with it (`every_end`, `unique`). $T_0$ is the logarithm of the wave function of the shape at late times.

> **Four dimensions are different.** There, $\log a$ appears in the term that does not depend on the size, with the factor $\Gamma(T_2,T_2)-4\,T_2^2$, where $T_2$ is $U$ times a number (`four`).

**Why the number of dimensions matters.** Each step down in the powers of the size divides by the power that is reached. At the power zero this is not possible, and a logarithm is needed if anything is left there. Curved space comes with $a^{2n-2}$, which is two powers below the background. All terms that grow then have odd powers if $n$ is odd, and a product of two of them cannot land on the power that would drive the logarithm.

**Real solutions, not only series.** A series can be right in every term and still say little about a solution. For small waves there is a direct argument. Take $z=1/a$ as the variable, take out the time of the matter and the phase that grows, and expand in the strength of gravity. Then the equation of each order is linear in this order and regular at $z=0$, which is the infinite future.

> **Every order stops, for every start.** At each order the correction has a limit. The distance to it is at most a number divided by the size ([Ladder](Ladder.lean) `every_order`).

[orders.py](orders.py) derives these equations in exact arithmetic for a wave with further terms, up to the second order in $\kappa$, and finds them regular. Then it follows two solutions to $z=0$. The further terms are chosen freely, so the numbers show the behavior and not a value for the real universe:

| Size since the start | First order, two starts | Second order, two starts |
|---|---|---|
| 10 | −1.22616, −3.20045 | 11.07369, 5.20255 |
| 100 | −1.21919, −3.19073 | 11.03592, 5.07470 |
| 1000 | −1.21913, −3.19070 | 11.03592, 5.07445 |
| no end | −1.21913, −3.19070 | 11.03592, 5.07444 |

**Without an expansion.** The [waves](../waves/README.md) study treats the same kind of constraint without an expansion in $\kappa$, for matter and any finite number of oscillators that are frozen in this way. Every solution settles, with an error that falls like $s^{-1/3}$, where $s$ is the square root of the volume ([Universe](../waves/Universe.lean) `ours_whole`). In the state that it settles to, the weight of each amplitude never changes. So the probabilities for the amplitude settle too. This says nothing about single orders, which is why the results above are needed.

## What this says about time

1. **A reason for doubt is gone.** The logarithm endangers the expansion from which Schrödinger's equation comes, as the papers say. In the amplitude no correction grows, at any order, and the expansion stays good at late times.
2. **A shared clock ties what it times.** The size of the universe is one clock for all waves. To first order this does not disturb any single wave. It shows only when two of them are compared, and the total over all waves is far too small to matter.
3. **Which variables are held fixed matters.** "The size is the clock" is only a complete statement if one also says what is kept fixed while the size changes. Here, keeping $h$ fixed gives a clean time, and a careless use of $v$ gives an error that looks like a failure of time.

4. **One logarithm is wanted.** In a universe that expands at a constant rate, the usual time is the logarithm of the size. The constraint puts it in one place, the phase of the matter, and nowhere else. A logarithm in a correction would mix the clock with what it times.

## Limits

- **Homogeneous spaces, or finitely many small waves.** The numbers −3/4 and −1/2 are for a free wave. The results for every order hold for a constraint of the form above. That covers homogeneous spaces with all terms of general relativity. For waves that vary in space, relativity has one constraint at every point, and here only the part with finitely many amplitudes is treated. For the full theory a paper of 2023 argues for the same picture and calls it a conjecture at all orders, see [Prior work](#prior-work).
- **Each order, not their sum.** That each order has a limit does not say that the orders add up. The statement without an expansion is the one from the [waves](../waves/README.md) study.
- **Waves that meet only through the expansion.** The statements about several waves are for free waves, or for waves that act on themselves. In general relativity waves also act on each other directly, and three of them are then tied already at the order $\sqrt\kappa$. The usual calculations of quantum fields treat this part. The formula for two waves and the sum of all ties are of first order and for the start without swings.
- **The start is formal.** Far in the past the correction is not small compared with the wave's own energy. The start without swings is chosen as in the literature.
- **An exact constant rate.** Real inflation slows down and ends.
- **Nothing that can be seen.** With the known bounds on inflation, $\kappa H_0^2$ is about $10^{-10}$ or smaller.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Kiefer and Krämer 2012, [arXiv:1103.4967](https://arxiv.org/abs/1103.4967), and Bini, Esposito, Kiefer, Krämer and Pessina 2013, [arXiv:1303.0531](https://arxiv.org/abs/1303.0531) | The same correction in the amplitude of a field, with the same energy squared. The term of fourth order is dropped, and the correction is assumed to vanish at late times. | **The nearest work.** There is no logarithm in it. It does not say so, because the logarithm was found later. |
| Brizuela, Kiefer and Krämer 2016, [arXiv:1511.05545](https://arxiv.org/abs/1511.05545) | The change to $v$. A more fundamental quantization would need "to complete the above-mentioned canonical transformation to the background degrees of freedom by correcting them with quadratic terms in the perturbations". | Names the step that is missing. It says that the Hamiltonian stays the same, which holds up to second order in the wave. It finds a "freezing" and no logarithm, after taking out the imaginary terms of its equation. The 2021 paper puts them back. |
| Chataignier and Krämer 2021, [arXiv:2011.06426](https://arxiv.org/abs/2011.06426) | The full first correction in $v$, equation 158, with the term of fourth order. It "diverges" at late times. The terms between different waves are left out. | The calculation that is repeated here, and the question about the terms between waves. |
| Brizuela and Muniain 2019, [arXiv:1901.08391](https://arxiv.org/abs/1901.08391) | A "logarithmic term, which slowly diverges", by another method. | Same variable $v$. |
| Chataignier, Kiefer and Moniz 2023, [arXiv:2306.14948](https://arxiv.org/abs/2306.14948) | A review. For its expansion, "one of the central issues" is "the validity of perturbation theory in the presence of secularly growing terms such as the logarithm". It suggests methods that sum up such terms. | Shows that the question was open then. |
| Sonet, Tronconi and Venturi 2026, [arXiv:2608.07164](https://arxiv.org/abs/2608.07164) | Mentions the "logarithmic contribution" and sends the reader to the 2021 paper for its "possible origin". | Names no solution. |
| Starobinsky 1983 (JETP Letters 37, 66, known here only through later papers), and Chakraborty, Chakravarty, Godet, Paul and Raju 2023, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) | The late-time series for general relativity without symmetry, by Starobinsky for the classical equations and by Chakraborty and coauthors for the constraint. A term called the anomaly "vanishes for d odd", where d is the number of dimensions of space. "Therefore we conjecture that the form of the solution (3.57) is valid to all orders in the κ-expansion." | **The nearest work for every order.** The reason with odd and even dimensions is known from there and from the older work on anomalies. It covers waves that vary in space. New here are a proof for homogeneous spaces at all orders with any order of the factors, the place of the time of the matter in the series, the limit for real solutions, and the link to the logarithm of the papers on inflation. |
| Castelló Gomar, Fernández-Méndez, Mena Marugán and Olmedo 2014, [arXiv:1407.0998](https://arxiv.org/abs/1407.0998) | The completed change of variables, in loop quantum cosmology. | Uses it for another purpose. |

No paper found says that the logarithm comes from the variable, or works out the ties between waves in this expansion. The search cannot show that there is none. The mathematics is elementary. No priority is claimed.

## What Lean does not cover

- The step from the constraint to the corrected equation, and from that to the two sets of equations. The second part is checked in exact arithmetic by [check.py](check.py).
- That the equations `Usual` are those of the 2021 paper. The script compares them with the formulas in print.
- That the constraint of general relativity for a homogeneous space has the form used in `Orders`. This is standard. `of_derivatives` shows that every kinetic term made of derivatives is allowed.
- That the equations of each order for small waves have the form used in `Ladder`. The script derives them for one wave up to the second order. At the lowest order the state is that of a free wave, which is known and regular.
- The step from the ties of all pairs to the weight in the state, and the counting of waves in a box. Lean has the formula for a pair and the integral.
- That the first-order change of a mean value is the sum over time of the rate in `through_mean`. This is standard perturbation theory.
- The names: wave, size, amplitude.

## Files

| File | Contents |
|---|---|
| [Reach.lean](Reach.lean) | A curve that is damped by the expansion and pushed by something bounded has a limit. Imports Mathlib only. Three audited declarations. |
| [Logarithm.lean](Logarithm.lean) | The usual variable. Imports `Reach`. Six. |
| [Calm.lean](Calm.lean) | The amplitude. Imports `Logarithm`. Six. |
| [Between.lean](Between.lean) | Several waves, and the mean energy of the wave itself. Imports `Calm`. Nine. |
| [Orders.lean](Orders.lean) | Every order at once, as series. Imports Mathlib only. Ten. |
| [Ladder.lean](Ladder.lean) | One order after the other, for real solutions. Imports Mathlib only. Three. |
| [Ties.lean](Ties.lean) | Which waves are tied at which order, any start, and the sum of all ties. Imports `Ladder`. Eight. |
| [ties.py](ties.py) | Three waves in the whole constraint up to the second order, and the sum of all ties. |
| [orders.py](orders.py) | The series with random further terms in three, four and five dimensions, in exact arithmetic. The equations of each order for a small wave, and the second table above. |
| [check.py](check.py) | The equations in exact arithmetic, for one wave and for two. The formula in print, the table above, the explicit solutions, and one wave beside another. |
