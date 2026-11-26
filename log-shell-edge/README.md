# How far automorphisms of a p-adic absolute Galois group move the ring of integers: to the edge of the log-shell, with an application to Step (v) of IUT IV

Version 1.2.0, 27 November 2026 (35 pages). DOI [10.5281/zenodo.24572663](https://doi.org/10.5281/zenodo.24572663).
Earlier versions: 1.1.0 (9 November 2026), DOI [10.5281/zenodo.24057859](https://doi.org/10.5281/zenodo.24057859);
1.0.0 (8 November 2026), DOI [10.5281/zenodo.24050445](https://doi.org/10.5281/zenodo.24050445). All versions:
[10.5281/zenodo.24050444](https://doi.org/10.5281/zenodo.24050444).

Let p be an odd prime and K/Q_p a finite extension with ramification index e ≤ p − 2. A continuous automorphism α of
the absolute Galois group G_K induces, through the mono-anabelian reconstruction, a Q_p-linear automorphism α_+ of K,
which preserves Λ = log U¹_K = 𝔪_K and the log-shell 𝔪_K^(1−e) but in general not the ring of integers 𝒪_K. The note
shows that for every integer m the Z_p-module spanned by all images of 𝔪_K^m is 𝔪_K^lo(m), where lo(m) is the largest
integer ≤ m congruent to 1 modulo e: the trivial upper bound from the invariance of Λ is attained, and the images of
𝒪_K span the whole log-shell.

For even degree, and for odd degree with residue degree at least 2, this follows from Kondo's description of the
kernel of the trace and Kondo's transvections, the preservation of traces shown by Hoshi–Nishio, and automorphisms of
free groups that mix the pairs of the Jannsen–Wingberg presentation. In odd degree with total ramification everything
is decided by one line in Λ/pΛ; to move it, the note constructs an automorphism of G_K modulo the third term of the
descending p-central series of the wild inertia group that shifts the generator x_1 towards x_2, and lifts it by
Wingberg's lifting theorem (Neukirch–Schmidt–Wingberg, (7.5.15)). As a by-product, for every finite extension k/Q_p of
odd degree d ≥ 3 there is an automorphism with α_+(y_1) ≠ y_1, the element whose existence Kondo left open in
Remark 1.10 of arXiv:2512.09231; when s(k) ≥ 2 (the maximal tamely ramified extension contains the p²-th roots of
unity), the lifting uses the form of the lifting theorem along the descending p^s-central series stated by Nishio
(arXiv:2609.19696, Prop. 2.6). There are also automorphisms that move (Q_p)_+ ⊂ k.

Application: in Step (v) of the proof of IUT IV, Theorem 1.10, at small places the actual (Ind1), (Ind2) always reach
the exact hull p^(⌈λ⌉ − 𝔡_I)·(R_I)^∼ of [`../three-tiers/`](../three-tiers/); the hypotheses λ ∈ Z and (U) of that note
are not needed. Among the bad places of the explicit initial Θ-datum D109, the one above 534775081 is of the
odd-degree, totally ramified kind.

Two types that are not small are also treated: on the cyclotomic boundary (p odd, e = p − 1, μ_p ⊂ K) the images of
𝒪_K span the log-shell p⁻¹Λ, and for K unramified over Q_2 every automorphism preserves every 𝔪_K^m, hence 𝒪_K. The
tool is that the group of principal units that become p-th powers in the unramified extension of degree p is
determined by the group. For small K of odd degree and on the cyclotomic boundary the union of the images is also
determined.

The image of the group Γ_K of induced maps modulo p (Section 6.6): if μ_p ⊄ K and [K:Q_p] is odd, or even and at
least 4, the image of Γ_K in GL(Λ/pΛ) is the whole affine group (W/pW) ⋊ GL(W/pW) allowed by the preservation of
traces (W = Λ ∩ ker Tr). In odd degree dim Γ_K ≥ d² − d − 1, and Γ_K is open in the group of trace-preserving
automorphisms of Λ if and only if det(Γ_K) is infinite. The only lattices between pΛ and Λ preserved by Γ_K are pΛ,
W + pΛ and Λ.

Relation to earlier work, in short: the induced maps α_+ and the fact that the ring of integers is not group-theoretic
are due to Hoshi; the preservation of traces to Hoshi–Nishio; the description of the kernel of the trace, the
transvections, Sp_2g(Z_p) in the image, and the question of Remark 1.10 to Kondo (arXiv:2512.09231, arXiv:2605.25428,
which proves the Hodge–Tate consequence in odd degree by a Haar-measure argument without explicit automorphisms); the
presentation to Jannsen–Wingberg; the lifting theorem to Wingberg, as stated in NSW (who use it in a construction of
outer automorphisms of G_Q_p that their errata, file dated 28 July 2026, state to contain a mistake, noticed by
S. Ishii) and, along the descending p^s-central series, by Nishio (arXiv:2609.19696), who uses it for finite subgroups
acting on the pairs (x_2, x_3), … . The note uses these and adds
the exact lattice computation, the shift of x_1 at the third level, the application to Step (v), the two types that
are not small, and the image of Γ_K modulo p (which strengthens Kondo's Sp_2g(Z_p) ⊆ Γ_K).

**No claim is made about the truth of Corollary 3.12 of IUT III or of the abc conjecture.** Many of the proofs are
checked in Lean 4 with Mathlib (folder `lean/`, Section 12 of the note), with the cited results, some classical
facts about local fields and, for Sections 6.5–6.6, some steps of the proofs taken as hypotheses; Lean does not check that these hypotheses state the cited results
correctly. The author's own reading of the proofs is still in progress.

## Changes in version 1.2.0

* New Section 6.5: in odd degree with s(k) ≥ 2 the automorphism moving y_1 still exists (Theorem 6.14), by Nishio's
  form of the lifting theorem (Theorem 6.12). This answers Question 10.5; Corollary 6.8 and Remark 6.9 hold for
  every k of odd degree.
* New Section 6.6: for μ_p ⊄ K, the image of Γ_K modulo p (odd degree, and even degree at least 4), a lower bound
  for the dimension in odd degree, and the stable lattices (Theorems 6.19, 6.20, 6.22, Corollary 6.23).
* The citations of the construction of outer automorphisms of G_Q_p in NSW (pp. 421–423) now say that the errata
  of NSW state that this construction contains a mistake. No result of the note uses it.
* Corrections: Theorem 3.1 states the direction of β (a lifting of α^{-1}, as in Jannsen–Wingberg); in the proof of
  Theorem 6.5, χ_0 = α (not α^{±1}), step (1) gives the computation behind the adjustment of x_0, and steps (3), (5)
  use that G_k/V^(3) is finitely generated instead of an automorphism of the free operator group.
* Section 12 and the folder `lean/` cover Sections 6.5 and 6.6 (nine new Lean files); three new scripts.

## Changes in version 1.1.0

* Correction of scope. Version 1.0.0 stated Wingberg's lifting theorem (Theorem 6.3) without a condition on s(k), and
  Theorem 6.5, Corollary 6.8 and Remark 6.9 for every k of odd degree. The form in NSW uses the descending p-central
  series and cannot be used when s(k) ≥ 2. The proof works when s(k) = 1, which holds whenever p ∤ e, and these
  statements are now restricted to that case; s(k) ≥ 2 is Remark 6.11 and Question 10.5. Since s = 1 for small K, the
  main theorem and Section 7 are unchanged.
* New Section 8 (two types that are not small), with two new scripts.
* New Section 12 (machine verification) and the folder `lean/`.

## Files

```
paper/log_shell_edge.pdf                   the note
paper/log_shell_edge.tex                   its LaTeX source, bibliography included
lean/                                      the Lean 4 formalization (Section 12); see lean/README.md
scripts/check_free_group.py                Section 4: the free-group identities (Z, H, J, the swap of pairs and their
                                           inverses, the boundary words, M(a) = a) and the abelianization matrices
scripts/check_lemma52.py                   Lemma 5.2: the determinant of the d images is -u^d (d = 2, ..., 12)
scripts/check_group_ring.py                steps (2)-(4) and (6) of the proof of Theorem 6.5 in finite models (25 pairs
                                           of a metacyclic group of order 4 to 27 and a nontrivial character)
scripts/check_boundary_lattices.py         Section 8: the lattice facts on the cyclotomic boundary and for fields
                                           unramified over Q_2, by exact arithmetic modulo p^10
scripts/check_boundary_orbits.py           Section 8: the orbit computations of Lemmas 8.7, 8.8 and Proposition 8.13 in
                                           models over F_p
scripts/check_group_ring_levels.py         Sections 6.5–6.6: the level-s finite models (s = 1, 2, 3) of Lemma 6.13,
                                           Theorem 6.14, Propositions 6.17, 6.21 and Lemma 6.18
scripts/check_modp_generation.py           Theorems 6.19 and 6.22: generation of the affine group, by group orders
                                           (needs sympy)
scripts/check_lie_dimension.py             Theorem 6.20: the dimension d^2 - d - 1 for g = 1, 2, 3
scripts/example_d109.py                    Example 7.3, reading the place data of D109 from
                                           ../iut-walkthrough/program/iut_compute.py
outputs/check_free_group_output.txt        python3 scripts/check_free_group.py
outputs/check_lemma52_output.txt           python3 scripts/check_lemma52.py
outputs/check_group_ring_output.txt        python3 scripts/check_group_ring.py
outputs/check_boundary_lattices_output.txt python3 scripts/check_boundary_lattices.py
outputs/check_boundary_orbits_output.txt   python3 scripts/check_boundary_orbits.py
outputs/check_group_ring_levels_output.txt python3 scripts/check_group_ring_levels.py
outputs/check_modp_generation_output.txt   python3 scripts/check_modp_generation.py
outputs/check_lie_dimension_output.txt     python3 scripts/check_lie_dimension.py
outputs/example_d109_output.txt            python3 scripts/example_d109.py
LICENSE                                    Creative Commons Attribution 4.0 International (CC BY 4.0)
SHA256SUMS                                 checksums of the files above
```

## Reproducing

From this folder (Python 3, standard library only; `check_modp_generation.py` needs sympy, and `example_d109.py` also
needs sympy, as the walkthrough program does):

```
python3 scripts/check_free_group.py        | diff - outputs/check_free_group_output.txt
python3 scripts/check_lemma52.py           | diff - outputs/check_lemma52_output.txt
python3 scripts/check_group_ring.py        | diff - outputs/check_group_ring_output.txt
python3 scripts/check_boundary_lattices.py | diff - outputs/check_boundary_lattices_output.txt
python3 scripts/check_boundary_orbits.py   | diff - outputs/check_boundary_orbits_output.txt
python3 scripts/check_group_ring_levels.py | diff - outputs/check_group_ring_levels_output.txt
python3 scripts/check_modp_generation.py   | diff - outputs/check_modp_generation_output.txt
python3 scripts/check_lie_dimension.py     | diff - outputs/check_lie_dimension_output.txt
python3 scripts/example_d109.py            | diff - outputs/example_d109_output.txt
sha256sum -c SHA256SUMS
```

The random samples use fixed seeds, so the outputs are reproduced byte for byte. The paper is built with pdflatex
(three runs) from `paper/log_shell_edge.tex`. For the Lean files (Lean v4.30.0, Mathlib v4.30.0):

```
cd lean
lake exe cache get
lake build
lake env lean Verify.lean
```

## Licence

The files in this folder are licensed under CC BY 4.0 (see `LICENSE`).
