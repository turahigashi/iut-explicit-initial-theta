import LogShellEdge.GroupRing
import LogShellEdge.Odd
import LogShellEdge.Symplectic

/-!
# The change of the relation under the maps of §6.5 and §6.6

The notation is that of `LogShellEdge.GroupRing` and of §6.5 of the note (level `s`): `R = R_s`,
`k = ℤ/p^s`, `M₁ = M₁^{(s)} = P/P^{p,2,s}` (free with basis `x̄₀, …, x̄_d`), `M₂ = M₂^{(s)}`, the `p^s`-th power
map `π = Π_s` and the commutator pairing `B = B_s`.

The basis of `M₁` is indexed by `Fin (d + 1)`: `b 0 = x̄₀` and `b i.succ = x̄_{i+1}` for `i : Fin d`, so that
`b i.succ` corresponds to `yᵢ` in the basis `y : Fin d → Λ` of the other files (`y 0 = y₁` of the note).

An operator endomorphism `ψ` of `P` that fixes `𝒢` and `x₀` induces an `R`-linear endomorphism `f` of `M₁`
with `f(x̄₀) = x̄₀`. Modulo `P^{p,3,s}` the relation `r` of Theorem 3.1 changes by `relChange rel f`, where
`rel f` is the image in `M₂` of the part of `r` that does not involve `x₀`, with every `xᵢ` replaced by an
element whose image is `f(x̄ᵢ)`:

* `relOdd` (odd degree `d = 2g + 1`): `x₁^{p^s} [x₁, x₁'] [x₂, x₃] ⋯ [x_{d-1}, x_d]`, with `x₁' ≡ δ x̄₁`
  (Lemma 6.13(v));
* `relEven` (even degree `d = 2g`): `x₁^{p^s} [x₁, x₂] [x₃, x₄] ⋯ [x_{d-1}, x_d]`.

That this is the change of `r` (the `p^s`-th power and the commutators are additive modulo `P^{p,3,s}`,
`p` odd) is part of the presentation calculus, which is not formalized; it enters through the hypothesis
`realize` of `LogShellEdge.Level`.

For the maps of Theorem 6.14, Proposition 6.17 and Proposition 6.21 this file proves that the change lies
in `I₀M₂` (`relChange_psiBar_mem`, `relChange_pairDiag_odd_mem`, `relChange_pairDiag_even_mem`,
`relChange_diagA_mem`, `relChange_shear_mem`) and computes the matrix of the induced map on the
coinvariants (`coinvMat_psiBar`, `coinvMat_pairDiag`, `coinvMat_shear2`).
-/

set_option autoImplicit false

noncomputable section

namespace LogShellEdge.GroupRing

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-! ## The relations and their change -/

/-- The part of the odd-degree relation (`d = 2g + 1`) that does not involve `x₀`, evaluated at `f`:
`Π(f x̄₁) + B(f x̄₁, δ f x̄₁) + ∑ᵢ B(f x̄_{2i+2}, f x̄_{2i+3})`. -/
def relOdd (π : M₁ →ₗ[R] M₂) (B : M₁ →+ M₁ →+ M₂) (δ : R) {g : ℕ}
    (b : Module.Basis (Fin (2 * g + 1 + 1)) R M₁) (f : M₁ →ₗ[R] M₁) : M₂ :=
  π (f (b (0 : Fin (2 * g + 1)).succ)) +
    B (f (b (0 : Fin (2 * g + 1)).succ)) (δ • f (b (0 : Fin (2 * g + 1)).succ)) +
    ∑ i : Fin g, B (f (b (uIdx i).succ)) (f (b (vIdx i).succ))

/-- The part of the even-degree relation (`d = 2g`, `g ≥ 1`) that does not involve `x₀`, evaluated at
`f`: `Π(f x̄₁) + ∑ᵢ B(f x̄_{2i+1}, f x̄_{2i+2})`. -/
def relEven (π : M₁ →ₗ[R] M₂) (B : M₁ →+ M₁ →+ M₂) {g : ℕ} (hg : 0 < g)
    (b : Module.Basis (Fin (2 * g + 1)) R M₁) (f : M₁ →ₗ[R] M₁) : M₂ :=
  π (f (b (Symp.ev (⟨0, hg⟩ : Fin g)).succ)) +
    ∑ i : Fin g, B (f (b (Symp.ev i).succ)) (f (b (Symp.od i).succ))

/-- The change `rel f - rel id` of the relation modulo `P^{p,3,s}`. -/
def relChange (rel : (M₁ →ₗ[R] M₁) → M₂) (f : M₁ →ₗ[R] M₁) : M₂ :=
  rel f - rel LinearMap.id

/-! ## The maps -/

section Maps

variable {ι : Type*} [DecidableEq ι]

/-- `b i ↦ a • b i`, `b j ↦ a' • b j`, the other basis vectors fixed (Propositions 6.17, 6.21(a)). -/
def pairDiag (b : Module.Basis ι R M₁) (i j : ι) (a a' : R) : M₁ →ₗ[R] M₁ :=
  b.constr ℕ fun l => if l = i then a • b i else if l = j then a' • b j else b l

/-- `b i₁ ↦ b i₁ + c • b i₃`, `b i₄ ↦ b i₄ + c' • b i₂`, the other basis vectors fixed
(Proposition 6.21(b), with `c' = -c†`). -/
def shear2 (b : Module.Basis ι R M₁) (i₁ i₃ i₄ i₂ : ι) (c c' : R) : M₁ →ₗ[R] M₁ :=
  b.constr ℕ fun l => if l = i₁ then b i₁ + c • b i₃ else if l = i₄ then b i₄ + c' • b i₂ else b l

theorem pairDiag_apply_left (b : Module.Basis ι R M₁) {i j : ι} (a a' : R) :
    pairDiag b i j a a' (b i) = a • b i := by
  simp [pairDiag]

theorem pairDiag_apply_right (b : Module.Basis ι R M₁) {i j : ι} (hij : i ≠ j) (a a' : R) :
    pairDiag b i j a a' (b j) = a' • b j := by
  simp [pairDiag, hij.symm]

theorem pairDiag_apply_other (b : Module.Basis ι R M₁) {i j l : ι} (hi : l ≠ i) (hj : l ≠ j)
    (a a' : R) : pairDiag b i j a a' (b l) = b l := by
  simp [pairDiag, hi, hj]

theorem shear2_apply_one (b : Module.Basis ι R M₁) {i₁ i₃ i₄ i₂ : ι} (c c' : R) :
    shear2 b i₁ i₃ i₄ i₂ c c' (b i₁) = b i₁ + c • b i₃ := by
  simp [shear2]

theorem shear2_apply_four (b : Module.Basis ι R M₁) {i₁ i₃ i₄ i₂ : ι} (h₁₄ : i₁ ≠ i₄) (c c' : R) :
    shear2 b i₁ i₃ i₄ i₂ c c' (b i₄) = b i₄ + c' • b i₂ := by
  simp [shear2, h₁₄.symm]

theorem shear2_apply_other (b : Module.Basis ι R M₁) {i₁ i₃ i₄ i₂ l : ι} (h₁ : l ≠ i₁) (h₄ : l ≠ i₄)
    (c c' : R) : shear2 b i₁ i₃ i₄ i₂ c c' (b l) = b l := by
  simp [shear2, h₁, h₄]

/-- `pairDiag` with units is an automorphism of `M₁` (inverse: the inverse units). -/
def pairDiagEquiv (b : Module.Basis ι R M₁) {i j : ι} (hij : i ≠ j) (a a' : Rˣ) : M₁ ≃ₗ[R] M₁ :=
  LinearEquiv.ofLinear (pairDiag b i j a a') (pairDiag b i j (a⁻¹ : Rˣ) (a'⁻¹ : Rˣ))
    (b.ext fun l => by
      by_cases hl : l = i
      · subst hl
        simp only [LinearMap.comp_apply, LinearMap.id_apply, pairDiag_apply_left, map_smul,
          smul_smul, Units.mul_inv, Units.inv_mul, one_smul]
      · by_cases hl' : l = j
        · subst hl'
          simp only [LinearMap.comp_apply, LinearMap.id_apply, pairDiag_apply_right b hij, map_smul,
            smul_smul, Units.mul_inv, Units.inv_mul, one_smul]
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, pairDiag_apply_other b hl hl'])
    (b.ext fun l => by
      by_cases hl : l = i
      · subst hl
        simp only [LinearMap.comp_apply, LinearMap.id_apply, pairDiag_apply_left, map_smul,
          smul_smul, Units.mul_inv, Units.inv_mul, one_smul]
      · by_cases hl' : l = j
        · subst hl'
          simp only [LinearMap.comp_apply, LinearMap.id_apply, pairDiag_apply_right b hij, map_smul,
            smul_smul, Units.mul_inv, Units.inv_mul, one_smul]
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, pairDiag_apply_other b hl hl'])

@[simp] theorem pairDiagEquiv_coe (b : Module.Basis ι R M₁) {i j : ι} (hij : i ≠ j) (a a' : Rˣ) :
    (pairDiagEquiv b hij a a' : M₁ →ₗ[R] M₁) = pairDiag b i j a a' := rfl

/-- `shear2` is an automorphism of `M₁` when `i₃, i₂ ∉ {i₁, i₄}` (inverse: `-c`, `-c'`). -/
def shear2Equiv (b : Module.Basis ι R M₁) {i₁ i₃ i₄ i₂ : ι} (h₁₄ : i₁ ≠ i₄) (h₃₁ : i₃ ≠ i₁)
    (h₃₄ : i₃ ≠ i₄) (h₂₁ : i₂ ≠ i₁) (h₂₄ : i₂ ≠ i₄) (c c' : R) : M₁ ≃ₗ[R] M₁ :=
  LinearEquiv.ofLinear (shear2 b i₁ i₃ i₄ i₂ c c') (shear2 b i₁ i₃ i₄ i₂ (-c) (-c'))
    (b.ext fun l => by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hl : l = i₁
      · rw [hl, shear2_apply_one, map_add, map_smul, shear2_apply_one, shear2_apply_other b h₃₁ h₃₄,
          neg_smul, add_neg_cancel_right]
      · by_cases hl' : l = i₄
        · rw [hl', shear2_apply_four b h₁₄, map_add, map_smul, shear2_apply_four b h₁₄,
            shear2_apply_other b h₂₁ h₂₄, neg_smul, add_neg_cancel_right]
        · rw [shear2_apply_other b hl hl', shear2_apply_other b hl hl'])
    (b.ext fun l => by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hl : l = i₁
      · rw [hl, shear2_apply_one, map_add, map_smul, shear2_apply_one, shear2_apply_other b h₃₁ h₃₄,
          neg_smul, neg_add_cancel_right]
      · by_cases hl' : l = i₄
        · rw [hl', shear2_apply_four b h₁₄, map_add, map_smul, shear2_apply_four b h₁₄,
            shear2_apply_other b h₂₁ h₂₄, neg_smul, neg_add_cancel_right]
        · rw [shear2_apply_other b hl hl', shear2_apply_other b hl hl'])

@[simp] theorem shear2Equiv_coe (b : Module.Basis ι R M₁) {i₁ i₃ i₄ i₂ : ι} (h₁₄ : i₁ ≠ i₄)
    (h₃₁ : i₃ ≠ i₁) (h₃₄ : i₃ ≠ i₄) (h₂₁ : i₂ ≠ i₁) (h₂₄ : i₂ ≠ i₄) (c c' : R) :
    (shear2Equiv b h₁₄ h₃₁ h₃₄ h₂₁ h₂₄ c c' : M₁ →ₗ[R] M₁) = shear2 b i₁ i₃ i₄ i₂ c c' := rfl

/-- The map `ψ̄` of Theorem 6.5 / 6.14 is an automorphism of `M₁` when `i₁, i₂, i₃` are distinct
(inverse: `psiBar b i₁ i₂ i₃ (-c) (-μ) (μ c - ν)`). -/
def psiBarEquiv (b : Module.Basis ι R M₁) {i₁ i₂ i₃ : ι} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃)
    (h₂₃ : i₂ ≠ i₃) (c μ ν : R) : M₁ ≃ₗ[R] M₁ :=
  LinearEquiv.ofLinear (psiBar b i₁ i₂ i₃ c μ ν) (psiBar b i₁ i₂ i₃ (-c) (-μ) (μ * c - ν))
    (b.ext fun l => by
      have h2 : ∀ (c' μ' ν' : R), psiBar b i₁ i₂ i₃ c' μ' ν' (b i₂) = b i₂ := fun c' μ' ν' =>
        psiBar_apply_other b i₁ i₂ i₃ c' μ' ν' (Ne.symm h₁₂) h₂₃
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hl : l = i₁
      · rw [hl, psiBar_apply_one, map_add, map_smul, psiBar_apply_one, h2, neg_smul,
          add_neg_cancel_right]
      · by_cases hl' : l = i₃
        · rw [hl']
          simp only [psiBar_apply_three b i₂ h₁₃, psiBar_apply_one, map_add, map_smul, h2]
          simp only [smul_add, smul_smul, neg_smul, neg_mul, sub_smul, neg_one_smul, smul_neg]
          abel
        · rw [psiBar_apply_other b i₁ i₂ i₃ _ _ _ hl hl', psiBar_apply_other b i₁ i₂ i₃ _ _ _ hl hl'])
    (b.ext fun l => by
      have h2 : ∀ (c' μ' ν' : R), psiBar b i₁ i₂ i₃ c' μ' ν' (b i₂) = b i₂ := fun c' μ' ν' =>
        psiBar_apply_other b i₁ i₂ i₃ c' μ' ν' (Ne.symm h₁₂) h₂₃
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hl : l = i₁
      · rw [hl, psiBar_apply_one, map_add, map_smul, psiBar_apply_one, h2, neg_smul,
          neg_add_cancel_right]
      · by_cases hl' : l = i₃
        · rw [hl']
          simp only [psiBar_apply_three b i₂ h₁₃, psiBar_apply_one, map_add, map_smul, h2]
          simp only [smul_add, smul_smul, neg_smul, neg_mul, sub_smul, neg_one_smul, smul_neg]
          abel
        · rw [psiBar_apply_other b i₁ i₂ i₃ _ _ _ hl hl', psiBar_apply_other b i₁ i₂ i₃ _ _ _ hl hl'])

@[simp] theorem psiBarEquiv_coe (b : Module.Basis ι R M₁) {i₁ i₂ i₃ : ι} (h₁₂ : i₁ ≠ i₂)
    (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) (c μ ν : R) :
    (psiBarEquiv b h₁₂ h₁₃ h₂₃ c μ ν : M₁ →ₗ[R] M₁) = psiBar b i₁ i₂ i₃ c μ ν := rfl

end Maps

/-! ## Sums that differ in one or two terms -/

theorem sum_sub_sum_of_eq_off {α : Type*} [AddCommGroup α] {g : ℕ} (F G : Fin g → α) (i₀ : Fin g)
    (h : ∀ i, i ≠ i₀ → F i = G i) : ∑ i, F i - ∑ i, G i = F i₀ - G i₀ := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single i₀ (fun i _ hi => by rw [h i hi, sub_self])
    (fun h => absurd (Finset.mem_univ _) h)

theorem sum_sub_sum_of_eq_off₂ {α : Type*} [AddCommGroup α] {g : ℕ} (F G : Fin g → α)
    (i₀ i₁ : Fin g) (h01 : i₀ ≠ i₁) (h : ∀ i, i ≠ i₀ → i ≠ i₁ → F i = G i) :
    ∑ i, F i - ∑ i, G i = (F i₀ - G i₀) + (F i₁ - G i₁) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_pair h01 (f := fun x => F x - G x)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [h i hi.1 hi.2, sub_self]

/-! ## The changes lie in `I₀M₂` -/

section Changes

variable (χ₀ : R →ₐ[k] k) (dag : R → R) (π : M₁ →ₗ[R] M₂) (B : M₁ →+ M₁ →+ M₂)

/-- Theorem 6.14 (and 6.5), step (4): the change of the odd relation under `ψ̄`
(`x̄₁ ↦ x̄₁ + c x̄₂`, `x̄₃ ↦ x̄₃ + μ x̄₁ + ν x̄₂`) is the element `E` of `LogShellEdge.GroupRing`. -/
theorem relChange_psiBar (δ : R) {g : ℕ} (hg : 0 < g)
    (b : Module.Basis (Fin (2 * g + 1 + 1)) R M₁) (c : R) :
    relChange (relOdd π B δ b)
        (psiBar b (0 : Fin (2 * g + 1)).succ (uIdx (⟨0, hg⟩ : Fin g)).succ
          (vIdx (⟨0, hg⟩ : Fin g)).succ c (mu dag c δ) (nu dag c δ)) =
      E π B dag c δ (b (0 : Fin (2 * g + 1)).succ) (b (uIdx (⟨0, hg⟩ : Fin g)).succ) := by
  set x1 := (0 : Fin (2 * g + 1)).succ with hx1
  set x2 := (uIdx (⟨0, hg⟩ : Fin g)).succ with hx2
  set x3 := (vIdx (⟨0, hg⟩ : Fin g)).succ with hx3
  have h12 : x1 ≠ x2 := by
    intro h; have := congrArg Fin.val h; simp [x1, x2, uIdx] at this
  have h13 : x1 ≠ x3 := by
    intro h; have := congrArg Fin.val h; simp [x1, x3, vIdx] at this
  have h23 : x2 ≠ x3 := by
    intro h; have := congrArg Fin.val h; simp [x2, x3, uIdx, vIdx] at this
  set f := psiBar b x1 x2 x3 c (mu dag c δ) (nu dag c δ) with hf
  have hf1 : f (b x1) = b x1 + c • b x2 := psiBar_apply_one b x1 x2 x3 c _ _
  have hf2 : f (b x2) = b x2 := psiBar_apply_other b x1 x2 x3 c _ _ (Ne.symm h12) h23
  have hf3 : f (b x3) = b x3 + mu dag c δ • b x1 + nu dag c δ • b x2 :=
    psiBar_apply_three b x2 h13 c _ _
  have hfo : ∀ i : Fin g, i ≠ ⟨0, hg⟩ →
      f (b (uIdx i).succ) = b (uIdx i).succ ∧ f (b (vIdx i).succ) = b (vIdx i).succ := by
    intro i hi
    have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
    refine ⟨psiBar_apply_other b x1 x2 x3 c _ _ ?_ ?_, psiBar_apply_other b x1 x2 x3 c _ _ ?_ ?_⟩ <;>
    · intro h; have := congrArg Fin.val h; simp [x1, x3, uIdx, vIdx] at this <;> omega
  have hs : ∑ i : Fin g, B (f (b (uIdx i).succ)) (f (b (vIdx i).succ)) =
      ∑ i : Fin g, B (b (uIdx i).succ) (b (vIdx i).succ) +
        (B (b x2) (mu dag c δ • b x1) + B (b x2) (nu dag c δ • b x2)) := by
    have := sum_sub_sum_of_eq_off (fun i : Fin g => B (f (b (uIdx i).succ)) (f (b (vIdx i).succ)))
      (fun i : Fin g => B (b (uIdx i).succ) (b (vIdx i).succ)) ⟨0, hg⟩
      (fun i hi => by simp only [(hfo i hi).1, (hfo i hi).2])
    rw [sub_eq_iff_eq_add'] at this
    rw [this]
    simp only [← hx2, ← hx3, hf2, hf3, map_add]
    abel
  unfold relChange relOdd
  simp only [LinearMap.id_apply]
  rw [hs, hf1]
  unfold E
  simp only [map_add, smul_add, AddMonoidHom.add_apply, smul_smul]
  abel

/-- Theorem 6.14: the change of the odd relation under `ψ̄` lies in `I₀M₂`. -/
theorem relChange_psiBar_mem (hmul : ∀ a b, dag (a * b) = dag b * dag a) (halt : ∀ u, B u u = 0)
    (hadj : ∀ a, AdjRule χ₀ dag B a) (δ : R) {g : ℕ} (hg : 0 < g)
    (b : Module.Basis (Fin (2 * g + 1 + 1)) R M₁) (c : R) (hc : χ₀ c = 0) :
    relChange (relOdd π B δ b)
        (psiBar b (0 : Fin (2 * g + 1)).succ (uIdx (⟨0, hg⟩ : Fin g)).succ
          (vIdx (⟨0, hg⟩ : Fin g)).succ c (mu dag c δ) (nu dag c δ)) ∈ kerSmul χ₀ M₂ := by
  rw [relChange_psiBar dag π B δ hg b c]
  exact E_mem χ₀ dag hmul π B halt hadj c δ hc _ _

/-- Proposition 6.17 (odd degree): for the pair `(x̄_{2i+2}, x̄_{2i+3})`, `a' ` with `a† a' = 1`, the change of
the relation under `x̄_{2i+2} ↦ a x̄_{2i+2}`, `x̄_{2i+3} ↦ a' x̄_{2i+3}` lies in `I₀M₂`. -/
theorem relChange_pairDiag_odd_mem (hadj : ∀ a, AdjRule χ₀ dag B a) (δ : R) {g : ℕ}
    (b : Module.Basis (Fin (2 * g + 1 + 1)) R M₁) (i : Fin g) (a a' : R) (haa' : dag a * a' = 1) :
    relChange (relOdd π B δ b) (pairDiag b (uIdx i).succ (vIdx i).succ a a') ∈ kerSmul χ₀ M₂ := by
  set f := pairDiag b (uIdx i).succ (vIdx i).succ a a' with hf
  have huv : (uIdx i).succ ≠ (vIdx i).succ := by
    intro h; have := congrArg Fin.val h; simp [uIdx, vIdx] at this
  have h1 : f (b (0 : Fin (2 * g + 1)).succ) = b (0 : Fin (2 * g + 1)).succ := by
    refine pairDiag_apply_other b ?_ ?_ a a' <;>
    · intro h; have := congrArg Fin.val h; simp [uIdx, vIdx] at this
  have hfo : ∀ l : Fin g, l ≠ i →
      f (b (uIdx l).succ) = b (uIdx l).succ ∧ f (b (vIdx l).succ) = b (vIdx l).succ := by
    intro l hl
    have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
    refine ⟨pairDiag_apply_other b ?_ ?_ a a', pairDiag_apply_other b ?_ ?_ a a'⟩ <;>
    · intro h; have := congrArg Fin.val h; simp [uIdx, vIdx] at this <;> omega
  have hs := sum_sub_sum_of_eq_off (fun l : Fin g => B (f (b (uIdx l).succ)) (f (b (vIdx l).succ)))
    (fun l : Fin g => B (b (uIdx l).succ) (b (vIdx l).succ)) i
    (fun l hl => by simp only [(hfo l hl).1, (hfo l hl).2])
  have key : relChange (relOdd π B δ b) f =
      B (a • b (uIdx i).succ) (a' • b (vIdx i).succ) - B (b (uIdx i).succ) (b (vIdx i).succ) := by
    unfold relChange relOdd
    simp only [LinearMap.id_apply, h1]
    rw [show ∀ (X Y Z : M₂), X + Y - (X + Z) = Y - Z from fun X Y Z => by abel, hs]
    simp only [hf, pairDiag_apply_left, pairDiag_apply_right b huv]
  rw [key]
  have := hadj a (b (uIdx i).succ) (a' • b (vIdx i).succ)
  rwa [smul_smul, haa', one_smul] at this

/-- Proposition 6.17 (even degree): the same for a pair `(x̄_{2i+1}, x̄_{2i+2})` other than the first. -/
theorem relChange_pairDiag_even_mem (hadj : ∀ a, AdjRule χ₀ dag B a) {g : ℕ} (hg : 0 < g)
    (b : Module.Basis (Fin (2 * g + 1)) R M₁) (i : Fin g) (hi : i ≠ ⟨0, hg⟩) (a a' : R)
    (haa' : dag a * a' = 1) :
    relChange (relEven π B hg b) (pairDiag b (Symp.ev i).succ (Symp.od i).succ a a') ∈
      kerSmul χ₀ M₂ := by
  set f := pairDiag b (Symp.ev i).succ (Symp.od i).succ a a' with hf
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have huv : (Symp.ev i).succ ≠ (Symp.od i).succ := by
    intro h; have := congrArg Fin.val h; simp at this <;> omega
  have h1 : f (b (Symp.ev (⟨0, hg⟩ : Fin g)).succ) = b (Symp.ev (⟨0, hg⟩ : Fin g)).succ := by
    refine pairDiag_apply_other b ?_ ?_ a a' <;>
    · intro h; have := congrArg Fin.val h; simp at this <;> omega
  have hfo : ∀ l : Fin g, l ≠ i →
      f (b (Symp.ev l).succ) = b (Symp.ev l).succ ∧ f (b (Symp.od l).succ) = b (Symp.od l).succ := by
    intro l hl
    have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
    refine ⟨pairDiag_apply_other b ?_ ?_ a a', pairDiag_apply_other b ?_ ?_ a a'⟩ <;>
    · intro h; have := congrArg Fin.val h; simp at this <;> omega
  have hs := sum_sub_sum_of_eq_off
    (fun l : Fin g => B (f (b (Symp.ev l).succ)) (f (b (Symp.od l).succ)))
    (fun l : Fin g => B (b (Symp.ev l).succ) (b (Symp.od l).succ)) i
    (fun l hl => by simp only [(hfo l hl).1, (hfo l hl).2])
  have key : relChange (relEven π B hg b) f =
      B (a • b (Symp.ev i).succ) (a' • b (Symp.od i).succ) -
        B (b (Symp.ev i).succ) (b (Symp.od i).succ) := by
    unfold relChange relEven
    simp only [LinearMap.id_apply, h1]
    rw [show ∀ (X Y Z : M₂), X + Y - (X + Z) = Y - Z from fun X Y Z => by abel, hs]
    simp only [hf, pairDiag_apply_left, pairDiag_apply_right b huv]
  rw [key]
  have := hadj a (b (Symp.ev i).succ) (a' • b (Symp.od i).succ)
  rwa [smul_smul, haa', one_smul] at this

/-- Proposition 6.21(a): if `χ₀(a) = 1` and `a† a' = 1`, the change of the even relation under
`x̄₁ ↦ a x̄₁`, `x̄₂ ↦ a' x̄₂` lies in `I₀M₂`: the `p^s`-th power term changes by `(a - 1) Π(x̄₁)`, and
`a - 1 ∈ I₀`. -/
theorem relChange_diagA_mem (hadj : ∀ a, AdjRule χ₀ dag B a) {g : ℕ} (hg : 0 < g)
    (b : Module.Basis (Fin (2 * g + 1)) R M₁) (a a' : R) (haa' : dag a * a' = 1) (ha : χ₀ a = 1) :
    relChange (relEven π B hg b)
        (pairDiag b (Symp.ev (⟨0, hg⟩ : Fin g)).succ (Symp.od (⟨0, hg⟩ : Fin g)).succ a a') ∈
      kerSmul χ₀ M₂ := by
  set i₀ : Fin g := ⟨0, hg⟩ with hi₀
  set f := pairDiag b (Symp.ev i₀).succ (Symp.od i₀).succ a a' with hf
  have huv : (Symp.ev i₀).succ ≠ (Symp.od i₀).succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hfo : ∀ l : Fin g, l ≠ i₀ →
      f (b (Symp.ev l).succ) = b (Symp.ev l).succ ∧ f (b (Symp.od l).succ) = b (Symp.od l).succ := by
    intro l hl
    have hl' : l.val ≠ 0 := fun h => hl (Fin.ext h)
    refine ⟨pairDiag_apply_other b ?_ ?_ a a', pairDiag_apply_other b ?_ ?_ a a'⟩ <;>
    · intro h; have := congrArg Fin.val h; simp [i₀] at this <;> omega
  have hs := sum_sub_sum_of_eq_off
    (fun l : Fin g => B (f (b (Symp.ev l).succ)) (f (b (Symp.od l).succ)))
    (fun l : Fin g => B (b (Symp.ev l).succ) (b (Symp.od l).succ)) i₀
    (fun l hl => by simp only [(hfo l hl).1, (hfo l hl).2])
  have key : relChange (relEven π B hg b) f =
      (a - 1) • π (b (Symp.ev i₀).succ) +
        (B (a • b (Symp.ev i₀).succ) (a' • b (Symp.od i₀).succ) -
          B (b (Symp.ev i₀).succ) (b (Symp.od i₀).succ)) := by
    unfold relChange relEven
    simp only [LinearMap.id_apply, ← hi₀]
    rw [show ∀ (X X' Y Z : M₂), X + Y - (X' + Z) = (X - X') + (Y - Z) from
      fun X X' Y Z => by abel, hs]
    simp only [hf, pairDiag_apply_left, pairDiag_apply_right b huv, map_smul, sub_smul, one_smul]
  rw [key]
  refine add_mem (smul_mem_kerSmul (by rw [map_sub, ha, map_one, sub_self]) _) ?_
  have := hadj a (b (Symp.ev i₀).succ) (a' • b (Symp.od i₀).succ)
  rwa [smul_smul, haa', one_smul] at this

/-- Proposition 6.21(b): if `χ₀(c) = 0`, the change of the even relation under `x̄₁ ↦ x̄₁ + c x̄₃`,
`x̄₄ ↦ x̄₄ - c† x̄₂` lies in `I₀M₂`. -/
theorem relChange_shear_mem (hadj : ∀ a, AdjRule χ₀ dag B a) {g : ℕ} (hg2 : 1 < g)
    (b : Module.Basis (Fin (2 * g + 1)) R M₁) (c : R) (hc : χ₀ c = 0) :
    relChange (relEven π B (by omega : 0 < g) b)
        (shear2 b (Symp.ev (⟨0, by omega⟩ : Fin g)).succ (Symp.ev (⟨1, hg2⟩ : Fin g)).succ
          (Symp.od (⟨1, hg2⟩ : Fin g)).succ (Symp.od (⟨0, by omega⟩ : Fin g)).succ c (-dag c)) ∈
      kerSmul χ₀ M₂ := by
  set i₀ : Fin g := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin g := ⟨1, hg2⟩ with hi₁
  set x1 := (Symp.ev i₀).succ with hx1
  set x2 := (Symp.od i₀).succ with hx2
  set x3 := (Symp.ev i₁).succ with hx3
  set x4 := (Symp.od i₁).succ with hx4
  have hne : ∀ {m n : Fin (2 * g + 1)}, m.val ≠ n.val → m ≠ n := fun h e => h (congrArg Fin.val e)
  have v1 : x1.val = 1 := by simp [x1, i₀]
  have v2 : x2.val = 2 := by simp [x2, i₀]
  have v3 : x3.val = 3 := by simp [x3, i₁]
  have v4 : x4.val = 4 := by simp [x4, i₁]
  set f := shear2 b x1 x3 x4 x2 c (-dag c) with hf
  have f1 : f (b x1) = b x1 + c • b x3 := shear2_apply_one b c _
  have f4 : f (b x4) = b x4 + (-dag c) • b x2 := shear2_apply_four b (hne (by omega)) c _
  have f2 : f (b x2) = b x2 := shear2_apply_other b (hne (by omega)) (hne (by omega)) c _
  have f3 : f (b x3) = b x3 := shear2_apply_other b (hne (by omega)) (hne (by omega)) c _
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hfo : ∀ l : Fin g, l ≠ i₀ → l ≠ i₁ →
      f (b (Symp.ev l).succ) = b (Symp.ev l).succ ∧ f (b (Symp.od l).succ) = b (Symp.od l).succ := by
    intro l hl0 hl1
    have hl0' : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
    have hl1' : l.val ≠ 1 := fun h => hl1 (Fin.ext h)
    refine ⟨shear2_apply_other b ?_ ?_ c _, shear2_apply_other b ?_ ?_ c _⟩ <;>
    · refine hne ?_; simp [v1, v4] <;> omega
  have hs := sum_sub_sum_of_eq_off₂
    (fun l : Fin g => B (f (b (Symp.ev l).succ)) (f (b (Symp.od l).succ)))
    (fun l : Fin g => B (b (Symp.ev l).succ) (b (Symp.od l).succ)) i₀ i₁ h01
    (fun l hl0 hl1 => by simp only [(hfo l hl0 hl1).1, (hfo l hl0 hl1).2])
  have key : relChange (relEven π B (by omega : 0 < g) b) f =
      c • π (b x3) + (B (c • b x3) (b x2) - B (b x3) (dag c • b x2)) := by
    unfold relChange relEven
    simp only [LinearMap.id_apply, ← hi₀, ← hx1]
    rw [show ∀ (X X' Y Z : M₂), X + Y - (X' + Z) = (X - X') + (Y - Z) from
      fun X X' Y Z => by abel, hs]
    simp only [← hx1, ← hx2, ← hx3, ← hx4, f1, f2, f3, f4]
    rw [map_add π, map_smul π, map_add B, AddMonoidHom.add_apply, map_add (B (b x3)), neg_smul,
      map_neg]
    abel
  rw [key]
  exact add_mem (smul_mem_kerSmul hc _) (hadj c (b x3) (b x2))

end Changes

/-! ## The induced maps on the coinvariants -/

section Coinv

variable (ε : R →ₐ[k] k)

/-- The matrix of the map that `f` induces on `Λ/p^sΛ` through `(V/V^{p,2,s})_𝒢 ≅ Λ/p^sΛ`,
`x̄_{i+1} ↦ ȳᵢ` (Lemma 6.13(vi); `x̄₀` maps to `0`): the entry `(j, i)` is `ε` of the coefficient of
`x̄_{j+1}` in `f(x̄_{i+1})`. -/
def coinvMat {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M₁) (f : M₁ →ₗ[R] M₁) (j i : Fin d) : k :=
  ε (b.repr (f (b i.succ)) j.succ)

/-- The matrix of `pairDiag` on the coinvariants: diagonal with `ε(a)`, `ε(a')` at `i₁`, `i₂`. -/
theorem coinvMat_pairDiag {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M₁) {i₁ i₂ : Fin d}
    (h₁₂ : i₁ ≠ i₂) (a a' : R) (j i : Fin d) :
    coinvMat ε b (pairDiag b i₁.succ i₂.succ a a') j i =
      if j = i then (if i = i₁ then ε a else if i = i₂ then ε a' else 1) else 0 := by
  unfold coinvMat
  have h12' : i₁.succ ≠ i₂.succ := fun h => h₁₂ (Fin.succ_injective _ h)
  by_cases hi1 : i = i₁
  · subst hi1
    simp only [pairDiag_apply_left, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Fin.succ_inj, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hj : j = i <;> simp [hj, eq_comm, Ne.symm]
  · by_cases hi2 : i = i₂
    · subst hi2
      simp only [pairDiag_apply_right b h12', map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, Fin.succ_inj, smul_eq_mul, mul_ite, mul_one, mul_zero, hi1, if_false]
      by_cases hj : j = i <;> simp [hj, eq_comm, Ne.symm]
    · rw [pairDiag_apply_other b (fun h => hi1 (Fin.succ_injective _ h))
        (fun h => hi2 (Fin.succ_injective _ h)), Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Fin.succ_inj, hi1, hi2, if_false]
      by_cases hj : j = i <;> simp [hj, eq_comm, Ne.symm]

/-- The matrix of `shear2` on the coinvariants: the identity plus `ε(c)` at `(i₃, i₁)` and `ε(c')` at
`(i₂, i₄)`. -/
theorem coinvMat_shear2 {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M₁) {i₁ i₃ i₄ i₂ : Fin d}
    (h₁₄ : i₁ ≠ i₄) (h₃₁ : i₃ ≠ i₁) (h₂₄ : i₂ ≠ i₄) (c c' : R) (j i : Fin d) :
    coinvMat ε b (shear2 b i₁.succ i₃.succ i₄.succ i₂.succ c c') j i =
      (if j = i then 1 else 0) + (if i = i₁ ∧ j = i₃ then ε c else 0) +
        (if i = i₄ ∧ j = i₂ then ε c' else 0) := by
  unfold coinvMat
  have h14' : i₁.succ ≠ i₄.succ := fun h => h₁₄ (Fin.succ_injective _ h)
  by_cases hi1 : i = i₁
  · subst hi1
    have hi4 : i ≠ i₄ := h₁₄
    simp only [shear2_apply_one, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Fin.succ_inj, smul_eq_mul, mul_ite, mul_one,
      mul_zero, hi4, false_and, if_false, add_zero, true_and]
    by_cases hj : j = i
    · subst hj; simp [h₃₁, Ne.symm h₃₁]
    · by_cases hj3 : j = i₃
      · subst hj3; simp [hj, Ne.symm hj]
      · simp [hj, Ne.symm hj, hj3, Ne.symm hj3]
  · by_cases hi4 : i = i₄
    · subst hi4
      simp only [shear2_apply_four b h14', map_add, map_smul, Module.Basis.repr_self,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, Fin.succ_inj, smul_eq_mul,
        mul_ite, mul_one, mul_zero, hi1, false_and, if_false, zero_add, true_and]
      by_cases hj : j = i
      · subst hj; simp [h₂₄, Ne.symm h₂₄]
      · by_cases hj2 : j = i₂
        · subst hj2; simp [hj, Ne.symm hj]
        · simp [hj, Ne.symm hj, hj2, Ne.symm hj2]
    · rw [shear2_apply_other b (fun h => hi1 (Fin.succ_injective _ h))
        (fun h => hi4 (Fin.succ_injective _ h)), Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Fin.succ_inj, hi1, hi4, false_and, if_false, add_zero]
      by_cases hj : j = i <;> simp [hj, eq_comm, Ne.symm]

/-- The matrix of `ψ̄` on the coinvariants: the identity plus `ε(c)` at `(i₂, i₁)`, `ε(μ)` at `(i₁, i₃)` and
`ε(ν)` at `(i₂, i₃)`. -/
theorem coinvMat_psiBar {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M₁) {i₁ i₂ i₃ : Fin d}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) (c μ ν : R) (j i : Fin d) :
    coinvMat ε b (psiBar b i₁.succ i₂.succ i₃.succ c μ ν) j i =
      (if j = i then 1 else 0) + (if i = i₁ ∧ j = i₂ then ε c else 0) +
        (if i = i₃ ∧ j = i₁ then ε μ else 0) + (if i = i₃ ∧ j = i₂ then ε ν else 0) := by
  unfold coinvMat
  have h13' : i₁.succ ≠ i₃.succ := fun h => h₁₃ (Fin.succ_injective _ h)
  by_cases hi1 : i = i₁
  · subst hi1
    simp only [psiBar_apply_one, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Fin.succ_inj, smul_eq_mul, mul_ite, mul_one,
      mul_zero, h₁₃, false_and, if_false, add_zero, true_and]
    by_cases hj : j = i
    · subst hj; simp [h₁₂, Ne.symm h₁₂]
    · by_cases hj2 : j = i₂
      · subst hj2; simp [hj, Ne.symm hj]
      · simp [hj, Ne.symm hj, hj2, Ne.symm hj2]
  · by_cases hi3 : i = i₃
    · subst hi3
      simp only [psiBar_apply_three b i₂.succ h13', map_add, map_smul, Module.Basis.repr_self,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, Fin.succ_inj, smul_eq_mul,
        mul_ite, mul_one, mul_zero, hi1, false_and, if_false, zero_add, true_and]
      by_cases hj : j = i
      · subst hj; simp [h₁₃, Ne.symm h₁₃, h₂₃, Ne.symm h₂₃]
      · by_cases hj1 : j = i₁
        · subst hj1; simp [hj, Ne.symm hj, h₁₂, Ne.symm h₁₂]
        · by_cases hj2 : j = i₂
          · subst hj2; simp [hj, Ne.symm hj, hj1, Ne.symm hj1]
          · simp [hj, Ne.symm hj, hj1, hj2, Ne.symm hj1, Ne.symm hj2]
    · rw [psiBar_apply_other b i₁.succ i₂.succ i₃.succ c μ ν (fun h => hi1 (Fin.succ_injective _ h))
        (fun h => hi3 (Fin.succ_injective _ h)), Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Fin.succ_inj, hi1, hi3, false_and, if_false, add_zero]
      by_cases hj : j = i <;> simp [hj, eq_comm, Ne.symm]

end Coinv

/-! ## `ε((a⁻¹)†) = χ₀(a)⁻¹` -/

/-- For a unit `a`, `a' = (a⁻¹)†` satisfies `a† a' = 1`. -/
theorem dag_mul_dag_inv (dag : R → R) (hmul : ∀ a b, dag (a * b) = dag b * dag a) (hdag₁ : dag 1 = 1)
    (a : Rˣ) : dag a * dag ((a⁻¹ : Rˣ) : R) = 1 := by
  rw [← hmul, Units.inv_mul, hdag₁]

/-- `ε((a⁻¹)†) χ₀(a) = 1` (Proposition 6.17: `ε(b) = χ₀(a)⁻¹`). -/
theorem eps_dag_inv_mul (ε χ₀ : R →ₐ[k] k) (dag : R → R) (hdag : ∀ a, ε (dag a) = χ₀ a) (a : Rˣ) :
    ε (dag ((a⁻¹ : Rˣ) : R)) * χ₀ a = 1 := by
  rw [hdag, ← map_mul, Units.inv_mul, map_one]

end LogShellEdge.GroupRing
