import LogShellEdge.RelChange
import LogShellEdge.Residue

/-!
# Level `s`: Theorem 6.14, Propositions 6.17 and 6.21 from one realization hypothesis

`OddLevel` and `EvenLevel` collect the data of §6.5 at level `s = s(K)` for `K/ℚ_p` with `μ_p ⊄ K`:

* the ring `R = R_s = (ℤ/p^s)[[𝒢]]` with `ε`, `χ₀ = χ₀^{(s)}` and `†`, the modules `M₁ = M₁^{(s)}` (basis
  `x̄₀, …, x̄_d`) and `M₂ = M₂^{(s)}` with `Π_s` and `B_s`, `θ = θ_s`, and in odd degree `δ` (Lemma 6.13(v));
* the hypotheses `adj` (Lemma 6.13(iii)) and `hθ` (Lemma 6.13(ii), `I₀ ⊆ θ_s R_s`), proved for finite
  group rings in `LogShellEdge.FiniteGroupRing`;
* the group `Γ = Γ_K` acting on `V = K` with the basis `y` of `Λ` (`y i = y_{i+1}` of the note);
* the hypothesis `realize`: an automorphism `f` of `M₁` with `f(x̄₀) = x̄₀`, whose matrix on the
  coinvariants keeps the coordinate of `y_*` (`y₁` in odd degree, `y₂` in even degree) and whose change of
  the relation lies in `θ_s M₂`, is realized by some `φ ∈ Γ` acting on `Λ/p^sΛ` by that matrix.

`realize` stands for the steps of the proofs that are not formalized: lifting `f` to an operator
endomorphism `ψ` of the free pro-`p` group `P` (fixing `𝒢` and `x₀`), the presentation calculus
(`ψ(r) r⁻¹ ≡ relChange rel f` modulo `P^{p,3,s}`), the correction of `x₀` (Lemma 6.13(iv)), the Hopf
property of the finitely generated group `G_K/V^{p,3,s}`, the lifting theorem (Theorem 6.12,
[Nishio26, Prop. 2.6]) and the identification `(V/V^{p,2,s})_𝒢 ≅ Λ/p^sΛ`, `x̄_{i+1} ↦ ȳᵢ`
(Lemma 6.13(vi)). The condition on the coordinate of `y_*` only weakens the hypothesis; the maps used
below satisfy it.

From `realize` and the identities of `LogShellEdge.RelChange` (proved here), we derive:
* `OddLevel.thm614`: Theorem 6.14 (`φ₊(y₁) ≡ y₁ + y₂`, `φ₊(yᵢ) ≡ yᵢ` modulo `p^sΛ`);
* `OddLevel.prop617`, `EvenLevel.prop617`: Proposition 6.17;
* `EvenLevel.prop621a`, `EvenLevel.prop621b`: Proposition 6.21.
-/

set_option autoImplicit false

noncomputable section

namespace LogShellEdge

open GroupRing

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- `x ≡ x' (mod p^s Λ)`: every coordinate of `x - x'` in the basis `y` has norm at most `‖p‖^s`. -/
def CongrPow {ι : Type} (y : Module.Basis ι ℚ_[p] V) (s : ℕ) (x x' : V) : Prop :=
  ∀ i, ‖y.repr (x - x') i‖ ≤ ‖(p : ℚ_[p])‖ ^ s

/-- The lift `c.val ∈ ℕ ⊂ ℚ_p` of `c ∈ ℤ/n`. -/
def liftS (p : ℕ) [Fact p.Prime] {n : ℕ} (c : ZMod n) : ℚ_[p] := ((c.val : ℕ) : ℚ_[p])

/-- The data of §6.5 at level `s` that do not depend on the parity of the degree `d`. -/
structure LevelBase (p : ℕ) [Fact p.Prime] (s : ℕ) (R : Type*) [Ring R] [Algebra (ZMod (p ^ s)) R]
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (d : ℕ) where
  /-- `s = s(K) ≥ 1` -/
  hs : 1 ≤ s
  /-- the augmentation `ε : R_s → ℤ/p^s` -/
  ε : R →ₐ[ZMod (p ^ s)] ZMod (p ^ s)
  /-- `χ₀^{(s)}` (the character by which `𝒢` acts on `μ_{p^s}`) extended to `R_s`; `I₀^{(s)} = ker χ₀` -/
  χ₀ : R →ₐ[ZMod (p ^ s)] ZMod (p ^ s)
  /-- the anti-automorphism `†` of `R_s` with `g† = χ₀(g) g⁻¹` -/
  dag : R → R
  hdag_add : ∀ a b, dag (a + b) = dag a + dag b
  hdag_mul : ∀ a b, dag (a * b) = dag b * dag a
  hdag_one : dag 1 = 1
  /-- `ε(a†) = χ₀(a)` -/
  hdag_eps : ∀ a, ε (dag a) = χ₀ a
  /-- the basis `x̄₀, …, x̄_d` of `M₁^{(s)} = P/P^{p,2,s}` -/
  b : Module.Basis (Fin (d + 1)) R M₁
  /-- the `p^s`-th power map `Π_s : M₁^{(s)} → M₂^{(s)}` -/
  π : M₁ →ₗ[R] M₂
  /-- the commutator pairing `B_s` -/
  B : M₁ →+ M₁ →+ M₂
  halt : ∀ u, B u u = 0
  /-- Lemma 6.13(iii) (for finite group rings: `FiniteGroupRing.adjRule_all`) -/
  adj : ∀ a, AdjRule χ₀ dag B a
  /-- `θ_s` (Lemma 6.13(i): the image of `r` in `M₁` is `θ_s x̄₀`) -/
  θ : R
  /-- Lemma 6.13(ii), the inclusion `I₀^{(s)} ⊆ θ_s R_s` (for finite group rings:
  `FiniteGroupRing.theta_ideal`) -/
  hθ : ∀ a, χ₀ a = 0 → ∃ r, a = θ * r
  /-- the group `Γ_K` of the maps `α₊` (Section 2.2) -/
  Γ : Subgroup (V ≃ₗ[ℚ_[p]] V)
  /-- `y i = log rec⁻¹(x_{i+1})`: a `ℤ_p`-basis of `Λ = log U¹` (Lemma 3.2; `U¹` has no torsion since
  `μ_p ⊄ K`) -/
  y : Module.Basis (Fin d) ℚ_[p] V
  /-- (Γ1): `γ(Λ) ⊆ Λ` -/
  hΓ1 : ∀ γ ∈ Γ, ∀ x, Integ y x → Integ y (γ x)

/-- Odd degree `d = 2g + 1` (§6.5): the relation `relOdd` and the realization hypothesis. -/
structure OddLevel (p : ℕ) [Fact p.Prime] (s : ℕ) (R : Type*) [Ring R] [Algebra (ZMod (p ^ s)) R]
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (g : ℕ) extends LevelBase p s R M₁ M₂ V (2 * g + 1) where
  /-- `x₁' ≡ δ x̄₁ (mod P^{p,2,s})` (Lemma 6.13(v)) -/
  δ : R
  /-- the realization hypothesis (see the module docstring); `y_* = y 0` -/
  realize : ∀ f : M₁ ≃ₗ[R] M₁, f (b 0) = b 0 →
    (∀ i, coinvMat ε b (f : M₁ →ₗ[R] M₁) 0 i = if i = 0 then 1 else 0) →
    (∃ ζ : M₂, θ • ζ = -relChange (relOdd π B δ b) (f : M₁ →ₗ[R] M₁)) →
    ∃ φ ∈ Γ, ∀ i, CongrPow y s (φ (y i))
      (∑ j, liftS p (coinvMat ε b (f : M₁ →ₗ[R] M₁) j i) • y j)

/-- Even degree `d = 2g` (§6.6): the relation `relEven` and the realization hypothesis; `y_* = y 1`. -/
structure EvenLevel (p : ℕ) [Fact p.Prime] (s : ℕ) (R : Type*) [Ring R] [Algebra (ZMod (p ^ s)) R]
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (g : ℕ) extends LevelBase p s R M₁ M₂ V (2 * g) where
  hg : 0 < g
  /-- the realization hypothesis (see the module docstring); `y_* = y 1 = y (Symp.od 0)` -/
  realize : ∀ f : M₁ ≃ₗ[R] M₁, f (b 0) = b 0 →
    (∀ i, coinvMat ε b (f : M₁ →ₗ[R] M₁) (Symp.od ⟨0, hg⟩) i =
      if i = Symp.od ⟨0, hg⟩ then 1 else 0) →
    (∃ ζ : M₂, θ • ζ = -relChange (relEven π B hg b) (f : M₁ →ₗ[R] M₁)) →
    ∃ φ ∈ Γ, ∀ i, CongrPow y s (φ (y i))
      (∑ j, liftS p (coinvMat ε b (f : M₁ →ₗ[R] M₁) j i) • y j)

/-! ## Elementary facts -/

theorem liftS_zero {n : ℕ} : liftS p (0 : ZMod n) = 0 := by
  simp [liftS]

theorem liftS_one {n : ℕ} (hn : 2 ≤ n) : liftS p (1 : ZMod n) = 1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  simp [liftS, ZMod.val_one]

/-- A sum `∑ⱼ liftS(cⱼ) yⱼ` with `cⱼ = 0` for `j ≠ i`. -/
theorem sum_liftS_single {d : ℕ} (y : Module.Basis (Fin d) ℚ_[p] V) {n : ℕ} (c : Fin d → ZMod n)
    (i : Fin d) (hc : ∀ j, j ≠ i → c j = 0) :
    ∑ j, liftS p (c j) • y j = liftS p (c i) • y i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hc j hj, liftS_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]

/-- A sum `∑ⱼ liftS(cⱼ) yⱼ` with `cⱼ = 0` for `j ∉ {i₁, i₂}`. -/
theorem sum_liftS_pair {d : ℕ} (y : Module.Basis (Fin d) ℚ_[p] V) {n : ℕ} (c : Fin d → ZMod n)
    (i₁ i₂ : Fin d) (h12 : i₁ ≠ i₂) (hc : ∀ j, j ≠ i₁ → j ≠ i₂ → c j = 0) :
    ∑ j, liftS p (c j) • y j = liftS p (c i₁) • y i₁ + liftS p (c i₂) • y i₂ := by
  rw [← Finset.sum_pair h12 (f := fun j => liftS p (c j) • y j)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [hc j hj.1 hj.2, liftS_zero, zero_smul]

/-- For a unit `a` of `R`, the unit `(a⁻¹)†` with inverse `a†`. -/
def dagInvUnit {R : Type*} [Ring R] (dag : R → R) (hmul : ∀ a b, dag (a * b) = dag b * dag a)
    (hone : dag 1 = 1) (a : Rˣ) : Rˣ where
  val := dag ((a⁻¹ : Rˣ) : R)
  inv := dag (a : R)
  val_inv := by rw [← hmul, Units.mul_inv, hone]
  inv_val := by rw [← hmul, Units.inv_mul, hone]

/-! ## Odd degree -/

namespace OddLevel

variable {s : ℕ} {R : Type*} [Ring R] [Algebra (ZMod (p ^ s)) R]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {g : ℕ}
  (L : OddLevel p s R M₁ M₂ V g)

/-- From `relChange ∈ I₀M₂` to the hypothesis of `realize` (Lemma 6.13(ii)). -/
theorem exists_zeta_of_mem {f : M₁ →ₗ[R] M₁}
    (h : relChange (relOdd L.π L.B L.δ L.b) f ∈ kerSmul L.χ₀ M₂) :
    ∃ ζ : M₂, L.θ • ζ = -relChange (relOdd L.π L.B L.δ L.b) f :=
  exists_theta_smul_eq L.χ₀ L.θ L.hθ (neg_mem h)

/-- Theorem 6.14: for `ρ₀ ∈ R` with `ε(ρ₀) = 1` and `1 - χ₀(ρ₀) = u` a unit (`α(ρ₀) ≢ 1 (mod p)`, which
exists since `μ_p ⊄ K`), there is `φ ∈ Γ` with `φ₊(y₁) ≡ y₁ + y₂` and `φ₊(yᵢ) ≡ yᵢ` (`2 ≤ i ≤ d`) modulo
`p^sΛ`. -/
theorem thm614 (hg : 0 < g) (ρ₀ : R) (t : ZMod (p ^ s)) (u : (ZMod (p ^ s))ˣ)
    (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t) :
    ∃ φ ∈ L.Γ, CongrPow L.y s (φ (L.y 0)) (L.y 0 + L.y (uIdx (⟨0, hg⟩ : Fin g))) ∧
      ∀ i, i ≠ 0 → CongrPow L.y s (φ (L.y i)) (L.y i) := by
  have hn : 2 ≤ p ^ s := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) L.hs
  set c : R := ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) • (ρ₀ - t • 1) with hc
  obtain ⟨hc0, hc1⟩ := c_spec_unit L.ε L.χ₀ ρ₀ t u hu hε hχ
  rw [← hc] at hc0 hc1
  set i₂ : Fin (2 * g + 1) := uIdx (⟨0, hg⟩ : Fin g) with hi₂
  set i₃ : Fin (2 * g + 1) := vIdx (⟨0, hg⟩ : Fin g) with hi₃
  have h12 : (0 : Fin (2 * g + 1)) ≠ i₂ := by
    intro h; have := congrArg Fin.val h; simp [i₂, uIdx] at this
  have h13 : (0 : Fin (2 * g + 1)) ≠ i₃ := by
    intro h; have := congrArg Fin.val h; simp [i₃, vIdx] at this
  have h23 : i₂ ≠ i₃ := by
    intro h; have := congrArg Fin.val h; simp [i₂, i₃, uIdx, vIdx] at this
  have hs12 : (0 : Fin (2 * g + 1)).succ ≠ i₂.succ := fun h => h12 (Fin.succ_injective _ h)
  have hs13 : (0 : Fin (2 * g + 1)).succ ≠ i₃.succ := fun h => h13 (Fin.succ_injective _ h)
  have hs23 : i₂.succ ≠ i₃.succ := fun h => h23 (Fin.succ_injective _ h)
  let F := psiBarEquiv L.b hs12 hs13 hs23 c (mu L.dag c L.δ) (nu L.dag c L.δ)
  have hF0 : F (L.b 0) = L.b 0 :=
    psiBar_apply_other L.b _ _ _ c _ _ (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  have hmat : ∀ j i, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j i =
      (if j = i then 1 else 0) + (if i = 0 ∧ j = i₂ then 1 else 0) := by
    intro j i
    rw [psiBarEquiv_coe, coinvMat_psiBar L.ε L.b h12 h13 h23, hc1,
      eps_mu L.ε L.χ₀ L.dag L.hdag_eps c L.δ hc0, eps_nu L.ε L.χ₀ L.dag L.hdag_eps c L.δ hc0]
    simp
  have hrow : ∀ i, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) 0 i = if i = 0 then 1 else 0 := by
    intro i
    have hn2 : ¬(i = 0 ∧ (0 : Fin (2 * g + 1)) = i₂) := fun h => h12 h.2
    rw [hmat, if_neg hn2, add_zero]
    by_cases hi : i = 0
    · rw [if_pos hi.symm, if_pos hi]
    · rw [if_neg (fun h => hi h.symm), if_neg hi]
  have hz : ∃ ζ : M₂, L.θ • ζ = -relChange (relOdd L.π L.B L.δ L.b) (F : M₁ →ₗ[R] M₁) :=
    L.exists_zeta_of_mem (relChange_psiBar_mem L.χ₀ L.dag L.π L.B L.hdag_mul L.halt L.adj L.δ hg
      L.b c hc0)
  obtain ⟨φ, hφ, hφy⟩ := L.realize F hF0 hrow hz
  refine ⟨φ, hφ, ?_, fun i hi => ?_⟩
  · have h := hφy 0
    have e0 : coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) 0 0 = 1 := by
      rw [hmat, if_pos rfl, if_neg (fun h => h12 h.2), add_zero]
    have e2 : coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) i₂ 0 = 1 := by
      rw [hmat, if_neg (Ne.symm h12), if_pos ⟨rfl, rfl⟩, zero_add]
    have ez : ∀ j, j ≠ 0 → j ≠ i₂ → coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j 0 = 0 := by
      intro j hj0 hj2
      rw [hmat, if_neg hj0, if_neg (fun h => hj2 h.2), add_zero]
    rwa [sum_liftS_pair L.y _ 0 i₂ h12 ez, e0, e2, liftS_one hn, one_smul, one_smul] at h
  · have h := hφy i
    have ei : coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) i i = 1 := by
      rw [hmat, if_pos rfl, if_neg (fun h => hi h.1), add_zero]
    have ez : ∀ j, j ≠ i → coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j i = 0 := by
      intro j hj
      rw [hmat, if_neg hj, if_neg (fun h => hi h.1), add_zero]
    rwa [sum_liftS_single L.y _ i ez, ei, liftS_one hn, one_smul] at h

/-- Proposition 6.17 (odd degree): for a unit `a` of `R_s` and the pair `(y_{2i+2}, y_{2i+3})`, there is
`φ ∈ Γ` acting on `Λ/p^sΛ` by `ȳ_{2i+2} ↦ ε(a) ȳ_{2i+2}`, `ȳ_{2i+3} ↦ ε((a⁻¹)†) ȳ_{2i+3}` and fixing the other
`ȳ_l`; here `ε((a⁻¹)†) = χ₀(a)⁻¹` (`eps_dag_inv_mul`). -/
theorem prop617 (i : Fin g) (a : Rˣ) :
    ∃ φ ∈ L.Γ, CongrPow L.y s (φ (L.y (uIdx i))) (liftS p (L.ε a) • L.y (uIdx i)) ∧
      CongrPow L.y s (φ (L.y (vIdx i))) (liftS p (L.ε (L.dag ((a⁻¹ : Rˣ) : R))) • L.y (vIdx i)) ∧
      ∀ l, l ≠ uIdx i → l ≠ vIdx i → CongrPow L.y s (φ (L.y l)) (L.y l) := by
  have hn : 2 ≤ p ^ s := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) L.hs
  set a' := dagInvUnit L.dag L.hdag_mul L.hdag_one a with ha'
  have huv : uIdx i ≠ vIdx i := by
    intro h; have := congrArg Fin.val h; simp [uIdx, vIdx] at this
  have hu0 : uIdx i ≠ 0 := by intro h; have := congrArg Fin.val h; simp [uIdx] at this
  have hv0 : vIdx i ≠ 0 := by intro h; have := congrArg Fin.val h; simp [vIdx] at this
  have hsuv : (uIdx i).succ ≠ (vIdx i).succ := fun h => huv (Fin.succ_injective _ h)
  let F := pairDiagEquiv L.b hsuv a a'
  have hF0 : F (L.b 0) = L.b 0 :=
    pairDiag_apply_other L.b (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm _ _
  have hmat : ∀ j l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l =
      if j = l then (if l = uIdx i then L.ε a else if l = vIdx i then L.ε a' else 1) else 0 := by
    intro j l
    rw [pairDiagEquiv_coe, coinvMat_pairDiag L.ε L.b huv]
  have hrow : ∀ l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) 0 l = if l = 0 then 1 else 0 := by
    intro l
    rw [hmat]
    by_cases hl : l = 0
    · subst hl; simp [Ne.symm hu0, Ne.symm hv0]
    · simp [hl, Ne.symm hl]
  have hz : ∃ ζ : M₂, L.θ • ζ = -relChange (relOdd L.π L.B L.δ L.b) (F : M₁ →ₗ[R] M₁) :=
    L.exists_zeta_of_mem (relChange_pairDiag_odd_mem L.χ₀ L.dag L.π L.B L.adj L.δ L.b i a a'
      (dag_mul_dag_inv L.dag L.hdag_mul L.hdag_one a))
  obtain ⟨φ, hφ, hφy⟩ := L.realize F hF0 hrow hz
  have hsum : ∀ l, ∑ j, liftS p (coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l) • L.y j =
      liftS p (if l = uIdx i then L.ε a else if l = vIdx i then L.ε a' else 1) • L.y l := by
    intro l
    rw [sum_liftS_single L.y _ l (fun j hj => by rw [hmat, if_neg hj]), hmat, if_pos rfl]
  refine ⟨φ, hφ, ?_, ?_, fun l hl1 hl2 => ?_⟩
  · have h := hφy (uIdx i); rwa [hsum, if_pos rfl] at h
  · have h := hφy (vIdx i); rwa [hsum, if_neg (Ne.symm huv), if_pos rfl] at h
  · have h := hφy l; rwa [hsum, if_neg hl1, if_neg hl2, liftS_one hn, one_smul] at h

/-- The conclusion of Theorem 6.5 modulo `pΛ`, for every level `s` (Theorem 6.14 reduced modulo `p`),
in the coordinate form used by the structures of Sections 5–8 (`OddTR.lift`, `OddKondo.lift`:
congruence modulo a submodule `N` that is `pΛ`; `OddLattice.lift`: the coordinates of the difference
have norm `≤ ‖p‖`). Thus those hypotheses follow from `realize`. -/
theorem lift_of_thm614 (hg : 0 < g) (ρ₀ : R) (t : ZMod (p ^ s))
    (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t) :
    ∃ φ ∈ L.Γ, ∀ i j : Fin (2 * g + 1),
      ‖L.y.repr (φ (L.y i) - (if i = 0 then L.y 0 + L.y ⟨1, by omega⟩ else L.y i)) j‖ ≤
        ‖(p : ℚ_[p])‖ := by
  obtain ⟨φ, hφ, h0, hi⟩ := L.thm614 hg ρ₀ t u hu hε hχ
  have e1 : uIdx (⟨0, hg⟩ : Fin g) = ⟨1, by omega⟩ := Fin.ext rfl
  have hpow : ‖(p : ℚ_[p])‖ ^ s ≤ ‖(p : ℚ_[p])‖ :=
    pow_le_of_le_one (norm_nonneg _) (le_of_lt Padic.norm_p_lt_one) (by have := L.hs; omega)
  refine ⟨φ, hφ, fun i j => ?_⟩
  by_cases h : i = 0
  · subst h
    have := h0 j
    rw [e1] at this
    simpa using this.trans hpow
  · have := hi i h j
    simpa [h] using this.trans hpow

/-- The same, modulo a submodule `N` described by the coordinates (e.g. `N = 𝔪^(1+e) = pΛ`). -/
theorem lift_mem_of_thm614 (hg : 0 < g) (N : Submodule ℤ_[p] V)
    (hN : ∀ x, x ∈ N ↔ ∀ j, ‖L.y.repr x j‖ ≤ ‖(p : ℚ_[p])‖) (ρ₀ : R) (t : ZMod (p ^ s))
    (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t) :
    ∃ φ ∈ L.Γ, ∀ i : Fin (2 * g + 1),
      φ (L.y i) - (if i = 0 then L.y 0 + L.y ⟨1, by omega⟩ else L.y i) ∈ N := by
  obtain ⟨φ, hφ, h⟩ := L.lift_of_thm614 hg ρ₀ t u hu hε hχ
  exact ⟨φ, hφ, fun i => (hN _).2 (h i)⟩

end OddLevel

/-! ## Even degree -/

namespace EvenLevel

variable {s : ℕ} {R : Type*} [Ring R] [Algebra (ZMod (p ^ s)) R]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {g : ℕ}
  (L : EvenLevel p s R M₁ M₂ V g)

theorem exists_zeta_of_mem {f : M₁ →ₗ[R] M₁}
    (h : relChange (relEven L.π L.B L.hg L.b) f ∈ kerSmul L.χ₀ M₂) :
    ∃ ζ : M₂, L.θ • ζ = -relChange (relEven L.π L.B L.hg L.b) f :=
  exists_theta_smul_eq L.χ₀ L.θ L.hθ (neg_mem h)

/-- Proposition 6.17 (even degree): a unit `a` and a pair `(y_{2i+1}, y_{2i+2})` other than the first. -/
theorem prop617 (i : Fin g) (hi : i ≠ ⟨0, L.hg⟩) (a : Rˣ) :
    ∃ φ ∈ L.Γ, CongrPow L.y s (φ (L.y (Symp.ev i))) (liftS p (L.ε a) • L.y (Symp.ev i)) ∧
      CongrPow L.y s (φ (L.y (Symp.od i)))
        (liftS p (L.ε (L.dag ((a⁻¹ : Rˣ) : R))) • L.y (Symp.od i)) ∧
      ∀ l, l ≠ Symp.ev i → l ≠ Symp.od i → CongrPow L.y s (φ (L.y l)) (L.y l) := by
  have hn : 2 ≤ p ^ s := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) L.hs
  set a' := dagInvUnit L.dag L.hdag_mul L.hdag_one a with ha'
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have huv : Symp.ev i ≠ Symp.od i := Symp.ev_ne_od i i
  have hstar : Symp.od (⟨0, L.hg⟩ : Fin g) ≠ Symp.ev i := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hstar' : Symp.od (⟨0, L.hg⟩ : Fin g) ≠ Symp.od i := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsuv : (Symp.ev i).succ ≠ (Symp.od i).succ := fun h => huv (Fin.succ_injective _ h)
  let F := pairDiagEquiv L.b hsuv a a'
  have hF0 : F (L.b 0) = L.b 0 :=
    pairDiag_apply_other L.b (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm _ _
  have hmat : ∀ j l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l =
      if j = l then (if l = Symp.ev i then L.ε a else if l = Symp.od i then L.ε a' else 1) else 0 := by
    intro j l
    rw [pairDiagEquiv_coe, coinvMat_pairDiag L.ε L.b huv]
  have hrow : ∀ l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) (Symp.od ⟨0, L.hg⟩) l =
      if l = Symp.od ⟨0, L.hg⟩ then 1 else 0 := by
    intro l
    rw [hmat]
    by_cases hl : l = Symp.od ⟨0, L.hg⟩
    · subst hl; simp [hstar, hstar']
    · simp [hl, Ne.symm hl]
  have hz : ∃ ζ : M₂, L.θ • ζ = -relChange (relEven L.π L.B L.hg L.b) (F : M₁ →ₗ[R] M₁) :=
    L.exists_zeta_of_mem (relChange_pairDiag_even_mem L.χ₀ L.dag L.π L.B L.adj L.hg L.b i hi a a'
      (dag_mul_dag_inv L.dag L.hdag_mul L.hdag_one a))
  obtain ⟨φ, hφ, hφy⟩ := L.realize F hF0 hrow hz
  have hsum : ∀ l, ∑ j, liftS p (coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l) • L.y j =
      liftS p (if l = Symp.ev i then L.ε a else if l = Symp.od i then L.ε a' else 1) • L.y l := by
    intro l
    rw [sum_liftS_single L.y _ l (fun j hj => by rw [hmat, if_neg hj]), hmat, if_pos rfl]
  refine ⟨φ, hφ, ?_, ?_, fun l hl1 hl2 => ?_⟩
  · have h := hφy (Symp.ev i); rwa [hsum, if_pos rfl] at h
  · have h := hφy (Symp.od i); rwa [hsum, if_neg (Ne.symm huv), if_pos rfl] at h
  · have h := hφy l; rwa [hsum, if_neg hl1, if_neg hl2, liftS_one hn, one_smul] at h

/-- Proposition 6.21(a): for a unit `a` with `χ₀^{(s)}(a) = 1`, there is `φ ∈ Γ` with
`φ₊(y₁) ≡ ε(a) y₁` and `φ₊(y_l) ≡ y_l` for `l ≠ 1`, modulo `p^sΛ`. -/
theorem prop621a (a : Rˣ) (ha : L.χ₀ a = 1) :
    ∃ φ ∈ L.Γ, CongrPow L.y s (φ (L.y (Symp.ev ⟨0, L.hg⟩))) (liftS p (L.ε a) • L.y (Symp.ev ⟨0, L.hg⟩)) ∧
      ∀ l, l ≠ Symp.ev ⟨0, L.hg⟩ → CongrPow L.y s (φ (L.y l)) (L.y l) := by
  have hn : 2 ≤ p ^ s := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) L.hs
  set i₀ : Fin g := ⟨0, L.hg⟩ with hi₀
  set a' := dagInvUnit L.dag L.hdag_mul L.hdag_one a with ha'
  have ha'1 : L.ε a' = 1 := by
    show L.ε (L.dag ((a⁻¹ : Rˣ) : R)) = 1
    rw [L.hdag_eps]
    have h := eps_dag_inv_mul L.ε L.χ₀ L.dag L.hdag_eps a
    rw [L.hdag_eps, ha, mul_one] at h
    exact h
  have huv : Symp.ev i₀ ≠ Symp.od i₀ := Symp.ev_ne_od i₀ i₀
  have hsuv : (Symp.ev i₀).succ ≠ (Symp.od i₀).succ := fun h => huv (Fin.succ_injective _ h)
  let F := pairDiagEquiv L.b hsuv a a'
  have hF0 : F (L.b 0) = L.b 0 :=
    pairDiag_apply_other L.b (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm _ _
  have hmat : ∀ j l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l =
      if j = l then (if l = Symp.ev i₀ then L.ε a else if l = Symp.od i₀ then L.ε a' else 1) else 0 := by
    intro j l
    rw [pairDiagEquiv_coe, coinvMat_pairDiag L.ε L.b huv]
  have hrow : ∀ l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) (Symp.od i₀) l =
      if l = Symp.od i₀ then 1 else 0 := by
    intro l
    rw [hmat]
    by_cases hl : l = Symp.od i₀
    · subst hl; simp [Ne.symm huv, ha'1]
    · simp [hl, Ne.symm hl]
  have hz : ∃ ζ : M₂, L.θ • ζ = -relChange (relEven L.π L.B L.hg L.b) (F : M₁ →ₗ[R] M₁) :=
    L.exists_zeta_of_mem (relChange_diagA_mem L.χ₀ L.dag L.π L.B L.adj L.hg L.b a a'
      (dag_mul_dag_inv L.dag L.hdag_mul L.hdag_one a) ha)
  obtain ⟨φ, hφ, hφy⟩ := L.realize F hF0 hrow hz
  have hsum : ∀ l, ∑ j, liftS p (coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l) • L.y j =
      liftS p (if l = Symp.ev i₀ then L.ε a else if l = Symp.od i₀ then L.ε a' else 1) • L.y l := by
    intro l
    rw [sum_liftS_single L.y _ l (fun j hj => by rw [hmat, if_neg hj]), hmat, if_pos rfl]
  refine ⟨φ, hφ, ?_, fun l hl1 => ?_⟩
  · have h := hφy (Symp.ev i₀); rwa [hsum, if_pos rfl] at h
  · have h := hφy l
    rw [hsum, if_neg hl1] at h
    by_cases hl2 : l = Symp.od i₀
    · rwa [if_pos hl2, ha'1, liftS_one hn, one_smul] at h
    · rwa [if_neg hl2, liftS_one hn, one_smul] at h

/-- Proposition 6.21(b): for `c ∈ I₀^{(s)}` with `ε(c) = 1` (`g ≥ 2`), there is `φ ∈ Γ` with
`φ₊(y₁) ≡ y₁ + y₃` and `φ₊(y_l) ≡ y_l` for `l ≠ 1`, modulo `p^sΛ`. -/
theorem prop621b (hg2 : 1 < g) (c : R) (hc0 : L.χ₀ c = 0) (hc1 : L.ε c = 1) :
    ∃ φ ∈ L.Γ, CongrPow L.y s (φ (L.y (Symp.ev ⟨0, L.hg⟩)))
        (L.y (Symp.ev ⟨0, L.hg⟩) + L.y (Symp.ev ⟨1, hg2⟩)) ∧
      ∀ l, l ≠ Symp.ev ⟨0, L.hg⟩ → CongrPow L.y s (φ (L.y l)) (L.y l) := by
  have hn : 2 ≤ p ^ s := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) L.hs
  set i₀ : Fin g := ⟨0, L.hg⟩ with hi₀
  set i₁ : Fin g := ⟨1, hg2⟩ with hi₁
  set j1 := Symp.ev i₀ with hj1
  set j2 := Symp.od i₀ with hj2
  set j3 := Symp.ev i₁ with hj3
  set j4 := Symp.od i₁ with hj4
  have hne : ∀ {m n : Fin (2 * g)}, m.val ≠ n.val → m ≠ n := fun h e => h (congrArg Fin.val e)
  have v1 : j1.val = 0 := by simp [j1, i₀]
  have v2 : j2.val = 1 := by simp [j2, i₀]
  have v3 : j3.val = 2 := by simp [j3, i₁]
  have v4 : j4.val = 3 := by simp [j4, i₁]
  have hsucc : ∀ {m n : Fin (2 * g)}, m ≠ n → m.succ ≠ n.succ :=
    fun h e => h (Fin.succ_injective _ e)
  let F := shear2Equiv L.b (hsucc (hne (by omega)) : j1.succ ≠ j4.succ)
    (hsucc (hne (by omega)) : j3.succ ≠ j1.succ) (hsucc (hne (by omega)) : j3.succ ≠ j4.succ)
    (hsucc (hne (by omega)) : j2.succ ≠ j1.succ) (hsucc (hne (by omega)) : j2.succ ≠ j4.succ)
    c (-L.dag c)
  have hF0 : F (L.b 0) = L.b 0 :=
    shear2_apply_other L.b (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm _ _
  have hmat : ∀ j l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l =
      (if j = l then 1 else 0) + (if l = j1 ∧ j = j3 then 1 else 0) := by
    intro j l
    rw [shear2Equiv_coe, coinvMat_shear2 L.ε L.b (hne (by omega)) (hne (by omega))
      (hne (by omega)), hc1, map_neg, L.hdag_eps, hc0, neg_zero]
    simp
  have hrow : ∀ l, coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) (Symp.od ⟨0, L.hg⟩) l =
      if l = Symp.od ⟨0, L.hg⟩ then 1 else 0 := by
    intro l
    rw [hmat]
    have h23 : Symp.od (⟨0, L.hg⟩ : Fin g) ≠ j3 := hne (by simp [v3])
    have hn3 : ¬(l = j1 ∧ Symp.od (⟨0, L.hg⟩ : Fin g) = j3) := fun h => h23 h.2
    rw [if_neg hn3, add_zero]
    by_cases hl : l = Symp.od ⟨0, L.hg⟩
    · rw [if_pos hl.symm, if_pos hl]
    · rw [if_neg (fun h => hl h.symm), if_neg hl]
  have hz : ∃ ζ : M₂, L.θ • ζ = -relChange (relEven L.π L.B L.hg L.b) (F : M₁ →ₗ[R] M₁) :=
    L.exists_zeta_of_mem (relChange_shear_mem L.χ₀ L.dag L.π L.B L.adj hg2 L.b c hc0)
  obtain ⟨φ, hφ, hφy⟩ := L.realize F hF0 hrow hz
  have h13 : j1 ≠ j3 := hne (by omega)
  refine ⟨φ, hφ, ?_, fun l hl => ?_⟩
  · have h := hφy j1
    have e1 : coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j1 j1 = 1 := by
      rw [hmat, if_pos rfl, if_neg (fun h => h13 h.2), add_zero]
    have e3 : coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j3 j1 = 1 := by
      rw [hmat, if_neg (Ne.symm h13), if_pos ⟨rfl, rfl⟩, zero_add]
    have ez : ∀ j, j ≠ j1 → j ≠ j3 → coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j j1 = 0 := by
      intro j hj1 hj3
      rw [hmat, if_neg hj1, if_neg (fun h => hj3 h.2), add_zero]
    rwa [sum_liftS_pair L.y _ j1 j3 h13 ez, e1, e3, liftS_one hn, one_smul, one_smul] at h
  · have h := hφy l
    have el : coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) l l = 1 := by
      rw [hmat, if_pos rfl, if_neg (fun h => hl h.1), add_zero]
    have ez : ∀ j, j ≠ l → coinvMat L.ε L.b (F : M₁ →ₗ[R] M₁) j l = 0 := by
      intro j hj
      rw [hmat, if_neg hj, if_neg (fun h => hl h.1), add_zero]
    rwa [sum_liftS_single L.y _ l ez, el, liftS_one hn, one_smul] at h

end EvenLevel

end LogShellEdge
