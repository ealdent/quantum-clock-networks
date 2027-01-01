# A continuum of vacuum metrics distinguished by one spatial direction

For a torus atlas at log scale s on branch c, a clipping window of radius a > 0 and any normalized gauge, take the first diagonal shape coordinate ξ in [0,a/2] and zero extra momentum. On |t| < a the actual Osgood.Static histories have

    N = −4/c,   shift = 0,
    q = exp(2(s+t)) diag(1+ξ/√2, 1−ξ/√2, 1).

EinsteinBand.gauge uses uniqueness of the smooth normalized gauge. The ambient metric in EinsteinBand.frames is the one used to compute the spacetime Ricci tensor. EinsteinBand.einstein gives Ric = (3 c²/16) g throughout this slab. These are spatially homogeneous, locally de Sitter metrics with different marked torus shapes. The shape is constant along each history. The scale expands. This example uses no gravitational wave or evolving shear.

EinsteinBand.joint_open verifies openness with respect to both shape and immersion jet. EinsteinBand.family derives continuity of the normal and its jet derivative from the joint smoothness of the ambient form and the inverse of its positive spatial restriction. At the horizontal launch jet the oriented normal is (1/|N|,0) for every label. Raising the first coordinate covector and testing it on itself gives exp(−2s)/(1+ξ/√2), a continuous injection.

EinsteinBand.separating applies the one-site Acts theorem. At every sufficiently small positive tilt, exact cancellation of the indicated commutator residual on all fiber vectors is equivalent to sharpness of the entire continuous readout algebra. The selected spatial coordinate covector and event are independent of the readout. This conclusion assumes the evaluation rules on the common domain and nonzero coupling. It does not construct a representation, prove full closure, or identify the spatial marking with a diffeomorphism-invariant local measurement.
