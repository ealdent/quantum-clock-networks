# What survives a change of clock?

Private follow-up to Arrow_of_Time.pdf. The mathematical arguments are in the supplied manuscript, authored with substantial research, writing and computing assistance from OpenAI's ChatGPT. No claim of priority or independent validation. This follow-up does not include new Lean proofs.

## Reproduce

Run with Python 3 and NumPy 2.3.5. The optional figure uses Matplotlib.

    sha256sum -c SHA256SUMS
    OPENBLAS_NUM_THREADS=1 python3 -Werror check_clocks.py
    python3 chart.py
    pdflatex -no-shell-escape -halt-on-error What_Survives_a_Clock_Change.tex
    pdflatex -no-shell-escape -halt-on-error What_Survives_a_Clock_Change.tex

The supplied results.txt is reference output. The manuscript can be rebuilt from shared.tex, the main TeX file and contrast.pdf. Chart curves are mathematical limits. Python computations are finite numerical cross-checks and use no external data. The exact checks in the mathematical text and the numerical evidence are separate.

The script verifies the matching inequality and its stronger skew-information version for random states and decompositions. The toy routine holds a stationary branch fixed, changes the physical clock readout, and computes opposite-reading entropy changes in bits per observed cell at q=2. It checks invariance of the three-cell observable directly. The final test compares 24 two-observable Gaussian-window numerical quadratures against the Fourier expressions for the second moments in Section 4b.

The existence theorem is for arbitrary ensembles of the same state of a specified record system. It does not grant a physical laboratory access to every ensemble. The order corollary relies on an embedding and the assumed topology. Neither agreement nor low conditional variances suffice to show that a curve has a temporal interpretation.
