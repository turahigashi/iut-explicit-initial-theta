import Mathlib

/-!
# The linear algebra in the proof of Theorem 6.20 (dimension of `Γ_K`, odd degree)

Matrices are in the basis `y₁, y₂, …, y_d` (`d = 2g + 1`) of `Λ ⊗ K` (`K = ℚ_p` in the note), indexed by
`Fin (2g + 1)`: index `0` is `y₁ = y_*`, the indices `i.succ` (`i : Fin (2g)`) are `W = ⟨y₂, …, y_d⟩` with
the symplectic form of Symplectic.lean, `ω(x, y) = xᵀ J y`.

* `tLie g`: `𝔱 = Lie T_K`, the matrices with row `0` zero (`Tr ∘ X = 0`); `finrank_tLie`: `d² - d`.
* `slPart g`: `W ⊕ 𝔰𝔩(W)`, the trace-zero part of `𝔱`; `finrank_slPart`: `d² - d - 1`.
* `blk A` (`A` on `W`), `colW w` (`w ∈ W`): the two kinds of elements of `𝔱`.
* `spLie g`: `𝔰𝔭(W) = {A | Aᵀ J + J A = 0}`; `symZero g`: `Λ²₀W`, the `ω`-self-adjoint trace-zero
  matrices `{C | Cᵀ J = J C, tr C = 0}`.
* `not_conformal_of_red`: a matrix over `ℤ_p` that reduces modulo `p` to `diag(λ, 1, …, 1)` (`λ ≠ 1`,
  `g ≥ 2`) is not conformal symplectic over `ℚ_p` (the `B'` of the proof).
* `conformal_of_normalizes`: a matrix `B'` with `B' 𝔰𝔭 B'⁻¹ ⊆ 𝔰𝔭` is conformal symplectic (`GSp` is the
  normalizer of `𝔰𝔭`; elementary proof through the elements `x ↦ ω(x, v) v` of `𝔰𝔭`).
* `slPart_le`: the main step. Let `𝔥 ⊆ 𝔱` be a subspace (the Lie algebra of `Γ_K`) that is a Lie
  subalgebra, is stable under conjugation by a set `G` of invertible matrices (the elements of `Γ_K`),
  contains `blk 𝔰𝔭` ([Kondo26, Lemma 3.3]), and such that `G` contains `diag(1, -1, …, -1)` (`-1 ∈ Sp`),
  an element `[[1, 0], [t, B]]` with `t ≠ 0` (Theorem 6.5 / 6.14), and for `g ≥ 2` an element
  `[[1, 0], [t', B']]` with `B'` not conformal symplectic (Proposition 6.17). Assume also the
  irreducibility of `Λ²₀W` under `𝔰𝔭(W)` for `g ≥ 2` (proved in the note; a hypothesis here). Then `W ⊕ 𝔰𝔩(W) ⊆ 𝔥`.
  The `W`-part uses `diag(1, -1, …)`: `X - Ad(diag(1, -1))X` is twice the `W`-part of `X`.
* `finrank_le_of`, `eq_tLie_iff`: `dim 𝔥 ≥ d² - d - 1`, and `𝔥 = 𝔱` iff `𝔥` has an element of nonzero trace.

Not formalized: that `Γ_K` is a `p`-adic Lie group [Kondo26, Lemma 1.7], that `dim Γ_K = dim 𝔥`, that
`Γ_K` is open in `T_K` iff `𝔥 = 𝔱`, that `Lie det(Γ_K) = tr 𝔥`, and the closed subgroups of `ℤ_p^×`.
-/

set_option autoImplicit false

noncomputable section

namespace LogShellEdge.LieDim

open Matrix

variable {K : Type*} [Field K] {g : ℕ}

/-- The Gram matrix `J` of `ω`: `J (2i+1) (2i) = 1`, `J (2i) (2i+1) = -1` (so `ω(x, y) = xᵀ J y` is
`Symp.omega`). -/
def Jm (K : Type*) [Field K] (g : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
  fun i j => if i.val % 2 = 1 ∧ j.val + 1 = i.val then 1
    else if i.val % 2 = 0 ∧ j.val = i.val + 1 then -1 else 0

/-- `𝔰𝔭(W)`. -/
def spLie (K : Type*) [Field K] (g : ℕ) : Submodule K (Matrix (Fin (2 * g)) (Fin (2 * g)) K) where
  carrier := {A | Aᵀ * Jm K g + Jm K g * A = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]

/-- `Λ²₀W`: the `ω`-self-adjoint matrices of trace zero. -/
def symZero (K : Type*) [Field K] (g : ℕ) : Submodule K (Matrix (Fin (2 * g)) (Fin (2 * g)) K) where
  carrier := {C | Cᵀ * Jm K g = Jm K g * C ∧ C.trace = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    refine ⟨?_, by rw [trace_add, ha.2, hb.2, add_zero]⟩
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, ha.1, hb.1]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    refine ⟨?_, by rw [trace_smul, ha.2, smul_zero]⟩
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ha.1]

/-- `𝔱 = Lie T_K`: the matrices whose row `0` is zero. -/
def tLie (K : Type*) [Field K] (g : ℕ) : Submodule K (Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K) where
  carrier := {X | ∀ j, X 0 j = 0}
  add_mem' := by
    intro a b ha hb j
    simp only [Set.mem_setOf_eq] at ha hb
    rw [Matrix.add_apply, ha j, hb j, add_zero]
  zero_mem' := by
    intro j
    rfl
  smul_mem' := by
    intro c a ha j
    simp only [Set.mem_setOf_eq] at ha
    rw [Matrix.smul_apply, ha j, smul_zero]

/-- `W ⊕ 𝔰𝔩(W)`: the trace-zero part of `𝔱`. -/
def slPart (K : Type*) [Field K] (g : ℕ) : Submodule K (Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K) where
  carrier := {X | (∀ j, X 0 j = 0) ∧ X.trace = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    exact ⟨fun j => by rw [Matrix.add_apply, ha.1 j, hb.1 j, add_zero],
      by rw [trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    exact ⟨fun j => by rw [Matrix.smul_apply, ha.1 j, smul_zero],
      by rw [trace_smul, ha.2, smul_zero]⟩

/-- `diag(0, A)`. -/
def blk (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K :=
  fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

/-- The element of `Hom(Λ/W, W) ⊆ 𝔱` with column `0` equal to `w` (below row `0`). -/
def colW (w : Fin (2 * g) → K) : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K :=
  fun i j => Fin.cases 0 (fun i' => if j = 0 then w i' else 0) i

/-- `[[1, 0], [t, B]]`. -/
def affMat (t : Fin (2 * g) → K) (B : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K :=
  fun i j => Fin.cases (if j = 0 then 1 else 0) (fun i' => Fin.cases (t i') (fun j' => B i' j') j) i

/-! ### Membership, and the algebra of `blk`, `colW`, `affMat` -/

theorem mem_spLie {A : Matrix (Fin (2 * g)) (Fin (2 * g)) K} :
    A ∈ spLie K g ↔ Aᵀ * Jm K g + Jm K g * A = 0 := Iff.rfl

theorem mem_symZero {C : Matrix (Fin (2 * g)) (Fin (2 * g)) K} :
    C ∈ symZero K g ↔ Cᵀ * Jm K g = Jm K g * C ∧ C.trace = 0 := Iff.rfl

theorem mem_tLie {X : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K} :
    X ∈ tLie K g ↔ ∀ j, X 0 j = 0 := Iff.rfl

theorem mem_slPart {X : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K} :
    X ∈ slPart K g ↔ (∀ j, X 0 j = 0) ∧ X.trace = 0 := Iff.rfl

theorem zero_ne_succ' (i : Fin (2 * g)) : (0 : Fin (2 * g + 1)) ≠ i.succ :=
  (Fin.succ_ne_zero i).symm

/-- `blk` as a linear map. -/
def blkₗ : Matrix (Fin (2 * g)) (Fin (2 * g)) K →ₗ[K] Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K where
  toFun := blk
  map_add' A C := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blk]
  map_smul' c A := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blk]

/-- `colW` as a linear map. -/
def colWₗ : (Fin (2 * g) → K) →ₗ[K] Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K where
  toFun := colW
  map_add' w w' := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [colW]
  map_smul' c w := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [colW]

theorem blk_add (A C : Matrix (Fin (2 * g)) (Fin (2 * g)) K) : blk (A + C) = blk A + blk C :=
  blkₗ.map_add A C

theorem blk_sub (A C : Matrix (Fin (2 * g)) (Fin (2 * g)) K) : blk (A - C) = blk A - blk C :=
  blkₗ.map_sub A C

theorem colW_sub (w w' : Fin (2 * g) → K) : colW (w - w') = colW w - colW w' :=
  colWₗ.map_sub w w'

theorem colW_neg (w : Fin (2 * g) → K) : colW (-w) = -colW w :=
  colWₗ.map_neg w

theorem colW_zero : colW (0 : Fin (2 * g) → K) = 0 :=
  colWₗ.map_zero

theorem colW_smul (c : K) (w : Fin (2 * g) → K) : colW (c • w) = c • colW w :=
  colWₗ.map_smul c w

theorem blk_mem_tLie (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) : blk A ∈ tLie K g := by
  intro j
  simp [blk]

theorem trace_blk (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) : (blk A).trace = A.trace := by
  simp [Matrix.trace, Fin.sum_univ_succ, blk]

theorem trace_colW (w : Fin (2 * g) → K) : (colW w).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_succ, colW]

/-- An element of `𝔱` is `colW w + blk A`. -/
theorem decomp {X : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K} (hX : X ∈ tLie K g) :
    X = colW (fun i => X i.succ 0) + blk (fun i j => X i.succ j.succ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [colW, blk, mem_tLie.mp hX]

theorem affMat_mul_affMat (t s : Fin (2 * g) → K) (B C : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    affMat t B * affMat s C = affMat (t + B *ᵥ s) (B * C) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, affMat, mulVec, dotProduct]

theorem affMat_zero_one : affMat (0 : Fin (2 * g) → K) 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [affMat, Matrix.one_apply, zero_ne_succ']

theorem affMat_inv {t : Fin (2 * g) → K} {B : Matrix (Fin (2 * g)) (Fin (2 * g)) K}
    (hB : IsUnit B.det) : (affMat t B)⁻¹ = affMat (-(B⁻¹ *ᵥ t)) B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [affMat_mul_affMat, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec,
    add_neg_cancel, affMat_zero_one]

theorem affMat_mul_colW (t w : Fin (2 * g) → K) (B : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    affMat t B * colW w = colW (B *ᵥ w) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, affMat, colW, mulVec, dotProduct]

theorem colW_mul_affMat (w s : Fin (2 * g) → K) (C : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    colW w * affMat s C = colW w := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, affMat, colW]

theorem affMat_mul_blk (t : Fin (2 * g) → K) (B A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    affMat t B * blk A = blk (B * A) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, affMat, blk]

theorem blk_mul_affMat (A C : Matrix (Fin (2 * g)) (Fin (2 * g)) K) (s : Fin (2 * g) → K) :
    blk A * affMat s C = colW (A *ᵥ s) + blk (A * C) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, affMat, blk, colW, mulVec, dotProduct]

theorem blk_mul_blk (A C : Matrix (Fin (2 * g)) (Fin (2 * g)) K) : blk A * blk C = blk (A * C) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blk]

theorem blk_mul_colW (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) (w : Fin (2 * g) → K) :
    blk A * colW w = colW (A *ᵥ w) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blk, colW, mulVec, dotProduct]

theorem colW_mul_blk (w : Fin (2 * g) → K) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    colW w * blk A = 0 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, blk, colW]

/-- `Ad([[1, 0], [t, B]]) (blk A) = colW (-B A B⁻¹ t) + blk (B A B⁻¹)`. -/
theorem conj_blk {t : Fin (2 * g) → K} {B : Matrix (Fin (2 * g)) (Fin (2 * g)) K}
    (hB : IsUnit B.det) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    affMat t B * blk A * (affMat t B)⁻¹ = colW (-((B * A * B⁻¹) *ᵥ t)) + blk (B * A * B⁻¹) := by
  rw [affMat_inv hB, affMat_mul_blk, blk_mul_affMat, mulVec_neg, mulVec_mulVec]

/-- `Ad(diag(1, -1, …, -1))` negates the `W`-part. -/
theorem conj_neg (w : Fin (2 * g) → K) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) K) :
    affMat (0 : Fin (2 * g) → K) (-1) * (colW w + blk A) * (affMat 0 (-1))⁻¹ =
      colW (-w) + blk A := by
  have hinv : (affMat (0 : Fin (2 * g) → K) (-1))⁻¹ = affMat 0 (-1) := by
    apply Matrix.inv_eq_right_inv
    rw [affMat_mul_affMat, mulVec_zero, add_zero, neg_mul_neg, Matrix.one_mul, affMat_zero_one]
  rw [hinv, Matrix.mul_add, Matrix.add_mul, affMat_mul_colW, colW_mul_affMat, affMat_mul_blk,
    blk_mul_affMat, mulVec_zero, colW_zero, zero_add, neg_mulVec, one_mulVec, Matrix.neg_mul,
    Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-! ### Dimensions -/

/-- Forgetting row `0`: `𝔱 ≅ K^{2g × (2g+1)}`. -/
def tLieEquiv : tLie K g ≃ₗ[K] Matrix (Fin (2 * g)) (Fin (2 * g + 1)) K where
  toFun X := fun i j => X.1 i.succ j
  invFun M := ⟨fun i j => Fin.cases 0 (fun i' => M i' j) i, fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    apply Subtype.ext
    ext i j
    cases i using Fin.cases
    · exact (mem_tLie.mp X.2 j).symm
    · rfl
  right_inv _ := rfl

/-- The trace on `𝔱`. -/
def trT : tLie K g →ₗ[K] K :=
  (Matrix.traceLinearMap (Fin (2 * g + 1)) K K).comp (tLie K g).subtype

/-- `W ⊕ 𝔰𝔩(W)` is the kernel of the trace on `𝔱`. -/
def kerEquiv : LinearMap.ker (trT (K := K) (g := g)) ≃ₗ[K] slPart K g where
  toFun x := ⟨x.1.1, x.1.2, LinearMap.mem_ker.mp x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem slPart_le_tLie : slPart K g ≤ tLie K g := fun _ hX => hX.1

theorem finrank_tLie : Module.finrank K (tLie K g) = (2 * g + 1) ^ 2 - (2 * g + 1) := by
  rw [tLieEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one]
  symm
  apply Nat.sub_eq_of_eq_add
  ring

theorem finrank_slPart : Module.finrank K (slPart K g) = (2 * g + 1) ^ 2 - (2 * g + 1) - 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have h := Submodule.finrank_mono (slPart_le_tLie (K := K) (g := 0))
    rw [finrank_tLie] at h
    norm_num at h ⊢
    exact h
  · have hsurj : LinearMap.range (trT (K := K) (g := g)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro a
      refine ⟨⟨blk (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ a), blk_mem_tLie _⟩, ?_⟩
      show (blk (Matrix.single (⟨0, by omega⟩ : Fin (2 * g)) ⟨0, by omega⟩ a)).trace = a
      rw [trace_blk, trace_single_eq_same]
    have h := LinearMap.finrank_range_add_finrank_ker (trT (K := K) (g := g))
    rw [hsurj, finrank_top, Module.finrank_self, kerEquiv.finrank_eq, finrank_tLie] at h
    omega

/-! ### The Gram matrix `J`, and the normalizer of `𝔰𝔭` -/

/-- The partner index of `i` (`2k ↔ 2k + 1`). -/
def pt (i : Fin (2 * g)) : Fin (2 * g) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

theorem Jm_transpose : (Jm K g)ᵀ = -Jm K g := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply]
  simp only [Jm]
  split_ifs <;> first | omega | simp

theorem Jm_mul_self : Jm K g * Jm K g = -1 := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_eq_single (pt i), Matrix.neg_apply, Matrix.one_apply]
  · have := i.isLt
    have := k.isLt
    simp only [Jm, pt, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  · intro j hj
    have hne : j.val ≠ if i.val % 2 = 0 then i.val + 1 else i.val - 1 := fun h => hj (Fin.ext h)
    have hz : Jm K g i j = 0 := by
      simp only [Jm]
      split_ifs at hne ⊢ <;> first | rfl | omega
    rw [hz, zero_mul]

theorem Jm_mulVec_mulVec (v : Fin (2 * g) → K) : Jm K g *ᵥ (Jm K g *ᵥ v) = -v := by
  rw [mulVec_mulVec, Jm_mul_self, neg_mulVec, one_mulVec]

theorem eq_zero_of_Jm_mulVec {v : Fin (2 * g) → K} (h : Jm K g *ᵥ v = 0) : v = 0 := by
  have := Jm_mulVec_mulVec (K := K) v
  rw [h, mulVec_zero] at this
  exact neg_eq_zero.mp this.symm

theorem eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (hM : IsUnit M.det) {v : n → K} (h : M *ᵥ v = 0) : v = 0 := by
  have : M⁻¹ *ᵥ (M *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  rw [← this, h, mulVec_zero]

theorem Jm_mem_spLie : Jm K g ∈ spLie K g := by
  rw [mem_spLie, Jm_transpose, Matrix.neg_mul, neg_add_cancel]

/-- The element `x ↦ ω(x, v) v` of `𝔰𝔭(W)`. -/
def Xv (v : Fin (2 * g) → K) : Matrix (Fin (2 * g)) (Fin (2 * g)) K := vecMulVec v (Jm K g *ᵥ v)

theorem Xv_mem (v : Fin (2 * g) → K) : Xv v ∈ spLie K g := by
  rw [mem_spLie, Xv, transpose_vecMulVec, vecMulVec_mul, mul_vecMulVec]
  have : v ᵥ* Jm K g = -(Jm K g *ᵥ v) := by
    rw [← mulVec_transpose, Jm_transpose, neg_mulVec]
  rw [this]
  ext i j
  simp [vecMulVec_apply]

/-- A matrix for which every vector is an eigenvector is scalar. -/
theorem eq_smul_one_of_forall (n : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ v : Fin n → K, ∃ c : K, M *ᵥ v = c • v) :
    ∃ c : K, M = c • (1 : Matrix (Fin n) (Fin n) K) := by
  have hoff : ∀ a b, a ≠ b → M a b = 0 := by
    intro a b hab
    obtain ⟨c, hc⟩ := hM (Pi.single b 1)
    have := congr_fun hc a
    simpa [mulVec, dotProduct, Pi.single_apply, hab] using this
  have hdiag : ∀ a b, M a a = M b b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨c, hc⟩ := hM (Pi.single a 1 + Pi.single b 1)
    have ha := congr_fun hc a
    have hb := congr_fun hc b
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.single_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, hab, Ne.symm hab, if_false, smul_eq_mul, add_zero, zero_add] at ha hb
    rw [hoff a b hab, add_zero] at ha
    rw [hoff b a (Ne.symm hab), zero_add] at hb
    rw [ha, hb]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by ext i j; exact i.elim0⟩
  · refine ⟨M ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [hdiag a ⟨0, hn⟩]
    · simp [hoff a b hab, hab]

/-- `GSp` is the normalizer of `𝔰𝔭`: if `B' A B'⁻¹ ∈ 𝔰𝔭` for all `A ∈ 𝔰𝔭`, then `B'ᵀ J B' = c J`. -/
theorem conformal_of_normalizes (B' : Matrix (Fin (2 * g)) (Fin (2 * g)) K) (hB : IsUnit B'.det)
    (h : ∀ A ∈ spLie K g, B' * A * B'⁻¹ ∈ spLie K g) : ∃ c : K, B'ᵀ * Jm K g * B' = c • Jm K g := by
  have hBT : IsUnit B'ᵀ.det := by rwa [det_transpose]
  -- `N = B'ᵀ J B'` satisfies `Aᵀ N + N A = 0` for all `A ∈ 𝔰𝔭`
  have hN : ∀ A ∈ spLie K g, Aᵀ * (B'ᵀ * Jm K g * B') + (B'ᵀ * Jm K g * B') * A = 0 := by
    intro A hA
    have h1 : (B' * A * B'⁻¹)ᵀ * Jm K g + Jm K g * (B' * A * B'⁻¹) = 0 := h A hA
    have h2 : B'ᵀ * ((B' * A * B'⁻¹)ᵀ * Jm K g + Jm K g * (B' * A * B'⁻¹)) * B' =
        Aᵀ * (B'ᵀ * Jm K g * B') + (B'ᵀ * Jm K g * B') * A := by
      rw [transpose_mul, transpose_mul, transpose_nonsing_inv]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left _ _ hBT, nonsing_inv_mul _ hB, Matrix.mul_one]
    rw [← h2, h1, Matrix.mul_zero, Matrix.zero_mul]
  -- every vector is an eigenvector of `J N` (use the elements `x ↦ ω(x, v) v` of `𝔰𝔭`)
  have key : ∀ v : Fin (2 * g) → K, ∃ c : K, (Jm K g * (B'ᵀ * Jm K g * B')) *ᵥ v = c • v := by
    intro v
    by_cases hv : Jm K g *ᵥ v = 0
    · refine ⟨0, ?_⟩
      rw [eq_zero_of_Jm_mulVec hv, mulVec_zero, smul_zero]
    · obtain ⟨i, hi⟩ : ∃ i, (Jm K g *ᵥ v) i ≠ 0 := Function.ne_iff.mp hv
      have hX := hN _ (Xv_mem v)
      rw [Xv, transpose_vecMulVec, vecMulVec_mul, mul_vecMulVec] at hX
      have hNv : (B'ᵀ * Jm K g * B') *ᵥ v =
          (-(v ᵥ* (B'ᵀ * Jm K g * B')) i / (Jm K g *ᵥ v) i) • (Jm K g *ᵥ v) := by
        funext a
        have := congr_fun (congr_fun hX a) i
        simp only [Matrix.add_apply, vecMulVec_apply, Matrix.zero_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hi]
        linear_combination this
      refine ⟨-(-(v ᵥ* (B'ᵀ * Jm K g * B')) i / (Jm K g *ᵥ v) i), ?_⟩
      rw [← mulVec_mulVec, hNv, mulVec_smul, Jm_mulVec_mulVec, smul_neg, neg_smul]
  obtain ⟨d, hd⟩ := eq_smul_one_of_forall (2 * g) _ key
  refine ⟨-d, ?_⟩
  calc B'ᵀ * Jm K g * B' = -(Jm K g * (Jm K g * (B'ᵀ * Jm K g * B'))) := by
        rw [← Matrix.mul_assoc (Jm K g) (Jm K g), Jm_mul_self, Matrix.neg_mul, Matrix.one_mul,
          neg_neg]
    _ = (-d) • Jm K g := by rw [hd, Matrix.mul_smul, Matrix.mul_one, neg_smul]

/-- `J` over an arbitrary ring (for the reduction modulo `p`). -/
def Jr (R : Type*) [Ring R] (g : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) R :=
  fun i j => if i.val % 2 = 1 ∧ j.val + 1 = i.val then 1
    else if i.val % 2 = 0 ∧ j.val = i.val + 1 then -1 else 0

theorem Jr_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : (Jr R g).map f = Jr S g := by
  ext i j
  simp only [Matrix.map_apply, Jr]
  split_ifs <;> simp

/-- The `B'` of the proof of Theorem 6.20 is not conformal symplectic: if `B'` has entries in `ℤ_p` and
reduces modulo `p` to `diag(λ, 1, …, 1)` with `λ ≠ 1`, and `g ≥ 2`, then `B'ᵀ J B' ≠ c J` for every
`c ∈ ℚ_p`. -/
theorem not_conformal_of_red (p : ℕ) [Fact p.Prime] (hg : 2 ≤ g)
    (B' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ_[p]) (lam : ZMod p) (hlam : lam ≠ 1)
    (hred : ∀ i j, PadicInt.toZMod (B' i j) =
      if i = j then (if i.val = 0 then lam else 1) else 0) :
    ¬∃ c : ℚ_[p], (B'.map ((↑) : ℤ_[p] → ℚ_[p]))ᵀ * Jm ℚ_[p] g * B'.map ((↑) : ℤ_[p] → ℚ_[p]) =
      c • Jm ℚ_[p] g := by
  rintro ⟨c, hc⟩
  have hmap : (B'.map ((↑) : ℤ_[p] → ℚ_[p]))ᵀ * Jm ℚ_[p] g * B'.map ((↑) : ℤ_[p] → ℚ_[p]) =
      (B'ᵀ * Jr ℤ_[p] g * B').map (PadicInt.Coe.ringHom (p := p)) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Jr_map]
    rfl
  rw [hmap] at hc
  -- the entries `(0, 1)` and `(2, 3)` of `c J` are both `-c`
  have e01 := congr_fun (congr_fun hc ⟨0, by omega⟩) ⟨1, by omega⟩
  have e23 := congr_fun (congr_fun hc ⟨2, by omega⟩) ⟨3, by omega⟩
  simp only [Matrix.map_apply, PadicInt.Coe.ringHom_apply, Matrix.smul_apply, Jm, smul_eq_mul]
    at e01 e23
  norm_num at e01 e23
  have hNeq : (B'ᵀ * Jr ℤ_[p] g * B') ⟨0, by omega⟩ ⟨1, by omega⟩ =
      (B'ᵀ * Jr ℤ_[p] g * B') ⟨2, by omega⟩ ⟨3, by omega⟩ := PadicInt.ext (e01.trans e23.symm)
  -- modulo `p` they are `-λ` and `-1`
  have hred' : B'.map PadicInt.toZMod = diagonal (fun i => if i.val = 0 then lam else 1) := by
    ext i j
    rw [Matrix.map_apply, hred, diagonal_apply]
  have hNred : (B'ᵀ * Jr ℤ_[p] g * B').map PadicInt.toZMod =
      diagonal (fun i : Fin (2 * g) => if i.val = 0 then lam else 1) * Jr (ZMod p) g *
        diagonal (fun i => if i.val = 0 then lam else 1) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Jr_map, hred', diagonal_transpose]
  have := congr_arg PadicInt.toZMod hNeq
  have r01 := congr_fun (congr_fun hNred ⟨0, by omega⟩) ⟨1, by omega⟩
  have r23 := congr_fun (congr_fun hNred ⟨2, by omega⟩) ⟨3, by omega⟩
  rw [Matrix.map_apply] at r01 r23
  rw [r01, r23] at this
  simp [mul_diagonal, diagonal_mul, Jr] at this
  exact hlam this

/-! ### `𝔰𝔭(W) ⊕ Λ²₀W = 𝔰𝔩(W)` -/

theorem trace_eq_zero_of_mem_spLie (h2 : (2 : K) ≠ 0) {A : Matrix (Fin (2 * g)) (Fin (2 * g)) K}
    (hA : A ∈ spLie K g) : A.trace = 0 := by
  rw [mem_spLie] at hA
  have h1 : A = Jm K g * (Aᵀ * Jm K g) := by
    have e : Jm K g * (Aᵀ * Jm K g + Jm K g * A) = 0 := by rw [hA, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc (Jm K g) (Jm K g) A, Jm_mul_self, Matrix.neg_mul,
      Matrix.one_mul] at e
    exact (add_neg_eq_zero.mp e).symm
  have h3 : A.trace = -A.trace := by
    conv_lhs => rw [h1]
    rw [trace_mul_comm, Matrix.mul_assoc, Jm_mul_self, Matrix.mul_neg, Matrix.mul_one, trace_neg,
      trace_transpose]
  have : (2 : K) * A.trace = 0 := by linear_combination h3
  exact (mul_eq_zero.mp this).resolve_left h2

/-- `𝔰𝔭(W)` acts on `Λ²₀W` by commutators. -/
theorem comm_mem_symZero {A C : Matrix (Fin (2 * g)) (Fin (2 * g)) K} (hA : A ∈ spLie K g)
    (hC : C ∈ symZero K g) : A * C - C * A ∈ symZero K g := by
  rw [mem_spLie] at hA
  rw [mem_symZero] at hC ⊢
  obtain ⟨hC1, -⟩ := hC
  refine ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
  have key : (A * C - C * A)ᵀ * Jm K g - Jm K g * (A * C - C * A) =
      Cᵀ * (Aᵀ * Jm K g + Jm K g * A) - (Cᵀ * Jm K g - Jm K g * C) * A
        - (Aᵀ * (Cᵀ * Jm K g - Jm K g * C) + (Aᵀ * Jm K g + Jm K g * A) * C) := by
    rw [transpose_sub, transpose_mul, transpose_mul]
    noncomm_ring
  rw [hA, hC1, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul,
    sub_zero, add_zero, sub_zero] at key
  exact sub_eq_zero.mp key

/-- `C = C_a + C_s` with `C_a ∈ 𝔰𝔭(W)` and `C_s ∈ Λ²₀W`, for `tr C = 0` (`C* = J⁻¹ Cᵀ J = -J Cᵀ J`). -/
theorem decomp_sp_sym (h2 : (2 : K) ≠ 0) (C : Matrix (Fin (2 * g)) (Fin (2 * g)) K)
    (hC : C.trace = 0) :
    (2 : K)⁻¹ • (C + Jm K g * Cᵀ * Jm K g) ∈ spLie K g ∧
    (2 : K)⁻¹ • (C - Jm K g * Cᵀ * Jm K g) ∈ symZero K g ∧
    (2 : K)⁻¹ • (C + Jm K g * Cᵀ * Jm K g) + (2 : K)⁻¹ • (C - Jm K g * Cᵀ * Jm K g) = C := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_spLie, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have e : (C + Jm K g * Cᵀ * Jm K g)ᵀ * Jm K g + Jm K g * (C + Jm K g * Cᵀ * Jm K g) =
        Jm K g * C * (Jm K g * Jm K g + 1) + (Jm K g * Jm K g + 1) * Cᵀ * Jm K g := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, Jm_transpose]
      noncomm_ring
    rw [e, Jm_mul_self, neg_add_cancel]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero]
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have e : (C - Jm K g * Cᵀ * Jm K g)ᵀ * Jm K g - Jm K g * (C - Jm K g * Cᵀ * Jm K g) =
        (Jm K g * Jm K g + 1) * Cᵀ * Jm K g - Jm K g * C * (Jm K g * Jm K g + 1) := by
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Jm_transpose]
      noncomm_ring
    rw [Jm_mul_self, neg_add_cancel] at e
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero] at e
    exact sub_eq_zero.mp e
  · rw [trace_smul, trace_sub, hC, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Jm_mul_self,
      Matrix.mul_neg, Matrix.mul_one, trace_neg, trace_transpose, hC]
    simp
  · rw [← smul_add, show C + Jm K g * Cᵀ * Jm K g + (C - Jm K g * Cᵀ * Jm K g) = (2 : K) • C by
      rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- For `g = 1`, `𝔰𝔩₂ = 𝔰𝔭₂`. -/
theorem sp_one (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) K) (hA : A.trace = 0) : A ∈ spLie K 1 := by
  rw [mem_spLie]
  have htr : A 0 0 + A 1 1 = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two] at hA
    exact hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Jm] <;>
    first | linear_combination htr | linear_combination -htr

/-- The main step of Theorem 6.20: `W ⊕ 𝔰𝔩(W) ⊆ 𝔥`. -/
theorem slPart_le (h2 : (2 : K) ≠ 0) (hg : 1 ≤ g)
    (𝔥 : Submodule K (Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K)) (h𝔱 : 𝔥 ≤ tLie K g)
    (hLie : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥)
    (G : Set (Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K)) (hGunit : ∀ γ ∈ G, IsUnit γ.det)
    (hAd : ∀ γ ∈ G, ∀ X ∈ 𝔥, γ * X * γ⁻¹ ∈ 𝔥)
    (hsp : ∀ A ∈ spLie K g, blk A ∈ 𝔥)
    (hneg : affMat 0 (-1) ∈ G)
    (hγ : ∃ t B, t ≠ 0 ∧ IsUnit B.det ∧ affMat t B ∈ G)
    (hγ' : 2 ≤ g → ∃ t' B', IsUnit B'.det ∧ affMat t' B' ∈ G ∧
      ¬∃ c : K, B'ᵀ * Jm K g * B' = c • Jm K g)
    (hIrr : 2 ≤ g → ∀ S : Submodule K (Matrix (Fin (2 * g)) (Fin (2 * g)) K), S ≤ symZero K g →
      (∀ A ∈ spLie K g, ∀ C ∈ S, A * C - C * A ∈ S) → S ≠ ⊥ → S = symZero K g) :
    slPart K g ≤ 𝔥 := by
  -- (1) the `W`-part of an element of `𝔥` is in `𝔥` (conjugation by `diag(1, -1, …, -1)`)
  have hcol : ∀ w A, colW w + blk A ∈ 𝔥 → colW w ∈ 𝔥 := by
    intro w A hX
    have h1 := hAd _ hneg _ hX
    rw [conj_neg] at h1
    have h3 : (colW w + blk A) - (colW (-w) + blk A) = (2 : K) • colW w := by
      rw [add_sub_add_right_eq_sub, colW_neg, sub_neg_eq_add, two_smul]
    have h4 := 𝔥.sub_mem hX h1
    rw [h3] at h4
    have h5 := 𝔥.smul_mem (2 : K)⁻¹ h4
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h5
  -- (2) some nonzero `colW w₀` is in `𝔥` (conjugate `blk J` by `[[1, 0], [t, B]]`)
  obtain ⟨w₀, hw₀, hw₀𝔥⟩ : ∃ w₀ : Fin (2 * g) → K, w₀ ≠ 0 ∧ colW w₀ ∈ 𝔥 := by
    obtain ⟨t, B, ht, hB, hγG⟩ := hγ
    have h1 := hAd _ hγG _ (hsp _ Jm_mem_spLie)
    rw [conj_blk hB] at h1
    refine ⟨_, ?_, hcol _ _ h1⟩
    intro h0
    apply ht
    have e1 : B *ᵥ (Jm K g *ᵥ (B⁻¹ *ᵥ t)) = 0 := by
      simpa only [mulVec_mulVec, Matrix.mul_assoc] using neg_eq_zero.mp h0
    exact eq_zero_of_mulVec_eq_zero (isUnit_nonsing_inv_det B hB)
      (eq_zero_of_Jm_mulVec (eq_zero_of_mulVec_eq_zero hB e1))
  -- (3) every `colW w` is in `𝔥` (bracket with the elements `x ↦ ω(x, v) v` of `𝔰𝔭`)
  have hcomm : ∀ A ∈ spLie K g, ∀ w, colW w ∈ 𝔥 → colW (A *ᵥ w) ∈ 𝔥 := by
    intro A hA w hw
    have := hLie _ (hsp A hA) _ hw
    rwa [blk_mul_colW, colW_mul_blk, sub_zero] at this
  have hgood : ∀ v, (Jm K g *ᵥ v) ⬝ᵥ w₀ ≠ 0 → colW v ∈ 𝔥 := by
    intro v hv
    have h1 := hcomm _ (Xv_mem v) _ hw₀𝔥
    rw [Xv, vecMulVec_mulVec, op_smul_eq_smul, colW_smul] at h1
    have h2 := 𝔥.smul_mem ((Jm K g *ᵥ v) ⬝ᵥ w₀)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hv, one_smul] at h2
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin (2 * g) → K, (Jm K g *ᵥ v₁) ⬝ᵥ w₀ ≠ 0 := by
    have hne : w₀ ᵥ* Jm K g ≠ 0 := by
      intro h0
      apply hw₀
      have : w₀ ᵥ* Jm K g ᵥ* Jm K g = -w₀ := by
        rw [vecMul_vecMul, Jm_mul_self, vecMul_neg, vecMul_one]
      rw [h0, zero_vecMul] at this
      exact neg_eq_zero.mp this.symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨Pi.single i 1, ?_⟩
    rwa [dotProduct_comm, dotProduct_mulVec, dotProduct_single, mul_one]
  have hall : ∀ w, colW w ∈ 𝔥 := by
    intro v
    by_cases hv : (Jm K g *ᵥ v) ⬝ᵥ w₀ = 0
    · have h1 : (Jm K g *ᵥ (v + v₁)) ⬝ᵥ w₀ ≠ 0 := by
        rwa [mulVec_add, add_dotProduct, hv, zero_add]
      have h2 := 𝔥.sub_mem (hgood _ h1) (hgood _ hv₁)
      rwa [← colW_sub, add_sub_cancel_right] at h2
    · exact hgood v hv
  -- (4) `𝔪 = {C | blk C ∈ 𝔥}` is stable under `[A, ·]` for `A ∈ 𝔰𝔭`
  have hbr : ∀ A ∈ spLie K g, ∀ C, blk C ∈ 𝔥 → blk (A * C - C * A) ∈ 𝔥 := by
    intro A hA C hC
    have := hLie _ (hsp A hA) _ hC
    rwa [blk_mul_blk, blk_mul_blk, ← blk_sub] at this
  -- (5) `blk 𝔰𝔩(W) ⊆ 𝔥`
  have htr : ∀ C, C.trace = 0 → blk C ∈ 𝔥 := by
    rcases (show g = 1 ∨ 2 ≤ g by omega) with rfl | hg2
    · intro C hC
      exact hsp C (sp_one C hC)
    · obtain ⟨t', B', hB', hγ'G, hnc⟩ := hγ' hg2
      have hns : ¬ ∀ A ∈ spLie K g, B' * A * B'⁻¹ ∈ spLie K g :=
        fun hn => hnc (conformal_of_normalizes B' hB' hn)
      simp only [not_forall] at hns
      obtain ⟨A, hA, hnot⟩ := hns
      have h1 := hAd _ hγ'G _ (hsp A hA)
      rw [conj_blk hB'] at h1
      -- `C = B' A B'⁻¹ ∈ 𝔪`, `C ∉ 𝔰𝔭`, `tr C = 0`
      have hC𝔥 : blk (B' * A * B'⁻¹) ∈ 𝔥 := by
        have := 𝔥.sub_mem h1 (hall (-((B' * A * B'⁻¹) *ᵥ t')))
        rwa [add_sub_cancel_left] at this
      have htrC : (B' * A * B'⁻¹).trace = 0 := by
        rw [trace_mul_cycle, nonsing_inv_mul _ hB', Matrix.one_mul]
        exact trace_eq_zero_of_mem_spLie h2 hA
      obtain ⟨hCa, hCs, hsum⟩ := decomp_sp_sym h2 _ htrC
      -- its `Λ²₀W`-part is a nonzero element of `𝔪`
      have hCs0 : (2 : K)⁻¹ • (B' * A * B'⁻¹ - Jm K g * (B' * A * B'⁻¹)ᵀ * Jm K g) ≠ 0 := by
        intro h0
        apply hnot
        rw [← hsum, h0, add_zero]
        exact hCa
      have hCs𝔥 :
          blk ((2 : K)⁻¹ • (B' * A * B'⁻¹ - Jm K g * (B' * A * B'⁻¹)ᵀ * Jm K g)) ∈ 𝔥 := by
        rw [eq_sub_of_add_eq' hsum, blk_sub]
        exact 𝔥.sub_mem hC𝔥 (hsp _ hCa)
      -- irreducibility of `Λ²₀W`
      have hS : 𝔥.comap blkₗ ⊓ symZero K g = symZero K g := by
        apply hIrr hg2 _ inf_le_right
        · intro A' hA' C' hC'
          rw [Submodule.mem_inf, Submodule.mem_comap] at hC' ⊢
          exact ⟨hbr A' hA' C' hC'.1, comm_mem_symZero hA' hC'.2⟩
        · rw [Submodule.ne_bot_iff]
          exact ⟨_, Submodule.mem_inf.mpr ⟨Submodule.mem_comap.mpr hCs𝔥, hCs⟩, hCs0⟩
      have hsym : ∀ C' ∈ symZero K g, blk C' ∈ 𝔥 := by
        intro C' hC'
        rw [← hS, Submodule.mem_inf, Submodule.mem_comap] at hC'
        exact hC'.1
      intro C' hC'
      obtain ⟨hCa', hCs', hsum'⟩ := decomp_sp_sym h2 C' hC'
      rw [← hsum', blk_add]
      exact 𝔥.add_mem (hsp _ hCa') (hsym _ hCs')
  -- (6) every element of `W ⊕ 𝔰𝔩(W)` is `colW w + blk C` with `tr C = 0`
  intro X hX
  rw [mem_slPart] at hX
  have hdec := decomp hX.1
  have htrX := hX.2
  rw [hdec, trace_add, trace_colW, trace_blk, zero_add] at htrX
  rw [hdec]
  exact 𝔥.add_mem (hall _) (htr _ htrX)

/-- `dim 𝔥 ≥ d² - d - 1`. -/
theorem finrank_le_of (𝔥 : Submodule K (Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K))
    (h : slPart K g ≤ 𝔥) : (2 * g + 1) ^ 2 - (2 * g + 1) - 1 ≤ Module.finrank K 𝔥 := by
  rw [← finrank_slPart (K := K)]
  exact Submodule.finrank_mono h

/-- `𝔥 = 𝔱` iff `𝔥` contains an element of nonzero trace (given `W ⊕ 𝔰𝔩(W) ⊆ 𝔥 ⊆ 𝔱`). -/
theorem eq_tLie_iff (𝔥 : Submodule K (Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) K))
    (h𝔱 : 𝔥 ≤ tLie K g) (h : slPart K g ≤ 𝔥) (hg : 1 ≤ g) :
    𝔥 = tLie K g ↔ ∃ X ∈ 𝔥, X.trace ≠ 0 := by
  constructor
  · intro heq
    refine ⟨blk (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1), ?_, ?_⟩
    · rw [heq]
      exact blk_mem_tLie _
    · rw [trace_blk, trace_single_eq_same]
      exact one_ne_zero
  · rintro ⟨X, hX, hXtr⟩
    apply le_antisymm h𝔱
    intro Y hY
    have hXt := mem_tLie.mp (h𝔱 hX)
    have h1 : Y - (Y.trace / X.trace) • X ∈ slPart K g := by
      rw [mem_slPart]
      refine ⟨fun j => ?_, ?_⟩
      · rw [Matrix.sub_apply, Matrix.smul_apply, mem_tLie.mp hY j, hXt j, smul_zero, sub_zero]
      · rw [trace_sub, trace_smul, smul_eq_mul, div_mul_cancel₀ _ hXtr, sub_self]
    have := 𝔥.add_mem (h h1) (𝔥.smul_mem (Y.trace / X.trace) hX)
    rwa [sub_add_cancel] at this

end LogShellEdge.LieDim
