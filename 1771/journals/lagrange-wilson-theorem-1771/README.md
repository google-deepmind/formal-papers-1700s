# Démonstration d’un Théorème nouveau concernant les nombres premiers

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `lagrange-wilson-theorem-1771` (Joseph-Louis Lagrange).

## Source & Attribution

- **Source:** Joseph-Louis Lagrange, *Démonstration d’un Théorème nouveau concernant les nombres premiers*, *Nouveaux Mémoires de l’Académie royale des Sciences et Belles-Lettres de Berlin* (1771); *Œuvres de Lagrange*, Tome III (Gauthier-Villars, 1869), pp. 425–438 — <https://fr.wikisource.org/wiki/M%C3%A9moires_extraits_des_recueils_de_l%E2%80%99Acad%C3%A9mie_royale_de_Berlin/D%C3%A9monstration_d%E2%80%99un_Th%C3%A9or%C3%A8me_nouveau_concernant_les_nombres_premiers>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `Papers.lagrange_wilson_theorem_1771.lemma_2_recurrence`
- `Papers.lagrange_wilson_theorem_1771.corollary_3_esymm`
- `Papers.lagrange_wilson_theorem_1771.theorem_4`
- `Papers.lagrange_wilson_theorem_1771.corollary_1_wilson`
- `Papers.lagrange_wilson_theorem_1771.corollary_1_general_congruence`
- `Papers.lagrange_wilson_theorem_1771.corollary_1_fermat`
- `Papers.lagrange_wilson_theorem_1771.corollary_2_folded`
- `Papers.lagrange_wilson_theorem_1771.corollary_2_four_mul_add_one`
- `Papers.lagrange_wilson_theorem_1771.corollary_2_four_mul_sub_one`
- `Papers.lagrange_wilson_theorem_1771.remark_1_wilson_iff`
- `Papers.lagrange_wilson_theorem_1771.remark_1_odd_criterion`
- `Papers.lagrange_wilson_theorem_1771.remark_1_four_mul_add_one_iff`
- `Papers.lagrange_wilson_theorem_1771.remark_1_four_mul_sub_one_iff`
- `Papers.lagrange_wilson_theorem_1771.remark_2_factorial_difference_identity`
- `Papers.lagrange_wilson_theorem_1771.remark_2_wilson_from_fermat`
- `Papers.lagrange_wilson_theorem_1771.remark_2_wilson_second_proof`
- `Papers.lagrange_wilson_theorem_1771.remark_3_part1`
- `Papers.lagrange_wilson_theorem_1771.remark_3_part2`
- `Papers.lagrange_wilson_theorem_1771.remark_3_part3`
- `Papers.lagrange_wilson_theorem_1771.remark_3_general`

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

- **Section 9, `1°`**: Following modern convention (`Nat.Prime`), `1` is not prime (`2 ≤ p` for any prime `p`). Consequently, `3` cannot appear as the second or third term of a prime arithmetic progression of length `≥ 3` with positive difference `a > 0` (eliminating Lagrange's remark on `1, 3, 5, 7`), so `remark_3_part1_four_terms` holds unconditionally for all four-term prime arithmetic progressions with `a > 0`.
