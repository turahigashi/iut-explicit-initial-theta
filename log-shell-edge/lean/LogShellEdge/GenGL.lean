import LogShellEdge.Symplectic

/-!
# Generating `GL(V)` and the affine group (the linear algebra of Theorems 6.19 and 6.22)

Over a field `F`:

* `transvF f w` (`f w = 0`): the transvection `x ↦ x + f(x) w`; `dilF f u λ` (`f u = 1`, `λ ≠ 0`): the
  dilation `x ↦ x + (λ - 1) f(x) u` of the line `F u` by `λ`, fixing `ker f`.
* `dilF_mul_dilF`: `D(u', H, λ⁻¹) ∘ D(u, H, λ) = (x ↦ x + (1 - λ) f(x) (u' - u))` for `u' - u ∈ H = ker f`
  (step (3) of the proof of Theorem 6.19).
* `eq_top_of_elementary`: a subgroup of `GL(V)` that contains, for a basis `e`, every elementary
  transvection `x ↦ x + c e_j^*(x) e_i` (`i ≠ j`) and every dilation `x ↦ x + (λ - 1) e_i^*(x) e_i`, is
  `GL(V)` (from Mathlib's `Matrix.diagonal_transvection_induction_of_det_ne_zero`).
* `eq_top_of_symplectic`: a subgroup of `GL(V)` that contains every symplectic transvection of a
  nondegenerate alternating form `B` and the dilations `D(u₀, v₀^⊥, λ)` (`B(u₀, v₀) = 1`, all `λ ≠ 0`),
  over a field with an element `λ ∉ {0, 1}`, is `GL(V)` (Theorem 6.19, step (3)). The proof is that of
  the note: `Sp` is transitive on the pairs `(u, v)` with `B(u, v) = 1` (`exists_pair_transv`), so all
  `D(u, v^⊥, λ)` are in the subgroup; composing two of them gives the transvections; every hyperplane is a
  `v^⊥`.
* `affGrp`, `extL`, `transL`, `affGrp_le`: the affine group `{g ∈ GL(F × W) | g(t, w)₁ = t}`; a subgroup
  of it that contains `{(t, w) ↦ (t, A w)}` for all `A ∈ GL(W)` and one translation `(t, w) ↦ (t, w + t u₀)`
  with `u₀ ≠ 0` contains all of it (Theorem 6.19, step (4)).
-/

set_option autoImplicit false

noncomputable section

namespace LogShellEdge.GenGL

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ## Transvections and dilations -/

/-- The linear map `x ↦ x + f(x) • w` (the underlying map of `transvF`). -/
def transvLin (f : Module.Dual F V) (w : V) : V →ₗ[F] V where
  toFun x := x + f x • w
  map_add' x y := by
    simp only [map_add, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    module

@[simp] theorem transvLin_apply (f : Module.Dual F V) (w : V) (x : V) :
    transvLin f w x = x + f x • w := rfl

/-- The transvection `x ↦ x + f(x) • w` (`f w = 0`). -/
def transvF (f : Module.Dual F V) (w : V) (hw : f w = 0) : V ≃ₗ[F] V :=
  LinearEquiv.ofLinear (transvLin f w) (transvLin f (-w))
    (LinearMap.ext fun x => by simp [hw])
    (LinearMap.ext fun x => by simp [hw])

@[simp] theorem transvF_apply (f : Module.Dual F V) (w : V) (hw : f w = 0) (x : V) :
    transvF f w hw x = x + f x • w := by
  rfl

/-- The linear map `x ↦ x + ((λ - 1) * f(x)) • u` (the underlying map of `dilF`). -/
def dilLin (f : Module.Dual F V) (u : V) (lam : F) : V →ₗ[F] V where
  toFun x := x + ((lam - 1) * f x) • u
  map_add' x y := by
    simp only [map_add, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    module

@[simp] theorem dilLin_apply (f : Module.Dual F V) (u : V) (lam : F) (x : V) :
    dilLin f u lam x = x + ((lam - 1) * f x) • u := rfl

/-- For `f u = 1`, the maps `dilLin f u λ` compose like the scalars `λ`. -/
theorem dilLin_comp_dilLin (f : Module.Dual F V) (u : V) (hu : f u = 1) (lam mu : F) :
    (dilLin f u lam).comp (dilLin f u mu) = dilLin f u (lam * mu) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, dilLin_apply, map_add, map_smul, hu, mul_one]
  module

theorem dilLin_one (f : Module.Dual F V) (u : V) : dilLin f u 1 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp

/-- The dilation `x ↦ x + ((λ - 1) * f(x)) • u` (`f u = 1`, `λ ≠ 0`). -/
def dilF (f : Module.Dual F V) (u : V) (hu : f u = 1) (lam : F) (hlam : lam ≠ 0) : V ≃ₗ[F] V :=
  LinearEquiv.ofLinear (dilLin f u lam) (dilLin f u lam⁻¹)
    (by rw [dilLin_comp_dilLin f u hu, mul_inv_cancel₀ hlam, dilLin_one])
    (by rw [dilLin_comp_dilLin f u hu, inv_mul_cancel₀ hlam, dilLin_one])

@[simp] theorem dilF_apply (f : Module.Dual F V) (u : V) (hu : f u = 1) (lam : F) (hlam : lam ≠ 0)
    (x : V) : dilF f u hu lam hlam x = x + ((lam - 1) * f x) • u := by
  rfl

/-- Step (3) of the proof of Theorem 6.19: `D(u', ker f, λ⁻¹) ∘ D(u, ker f, λ)` is the transvection
`x ↦ x + ((1 - λ) f(x)) (u' - u)`. -/
theorem dilF_mul_dilF (f : Module.Dual F V) (u u' : V) (hu : f u = 1) (hu' : f u' = 1) (lam : F)
    (hlam : lam ≠ 0) (x : V) :
    (dilF f u' hu' lam⁻¹ (inv_ne_zero hlam) * dilF f u hu lam hlam) x = x + ((1 - lam) * f x) • (u' - u) := by
  rw [LinearEquiv.mul_apply, dilF_apply, dilF_apply]
  simp only [map_add, map_smul, hu, smul_eq_mul, mul_one]
  have hc : (lam⁻¹ - 1) * (f x + (lam - 1) * f x) = (1 - lam) * f x := by
    linear_combination (f x) * mul_inv_cancel₀ hlam
  rw [hc]
  module

/-! ## Generation by elementary matrices -/

/-- `N` is the matrix, in the basis `e`, of an element of the subgroup `H`. -/
def MatIn {n : Type*} [Fintype n] [DecidableEq n] (e : Module.Basis n F V)
    (H : Subgroup (V ≃ₗ[F] V)) (N : Matrix n n F) : Prop :=
  ∃ h ∈ H, LinearMap.toMatrix e e (h : V →ₗ[F] V) = N

theorem matIn_mul {n : Type*} [Fintype n] [DecidableEq n] {e : Module.Basis n F V}
    {H : Subgroup (V ≃ₗ[F] V)} {A B : Matrix n n F} (hA : MatIn e H A) (hB : MatIn e H B) :
    MatIn e H (A * B) := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  exact ⟨a * b, H.mul_mem ha hb, by rw [LinearEquiv.coe_toLinearMap_mul, LinearMap.toMatrix_mul]⟩

/-- A subgroup of `GL(V)` containing all elementary transvections and dilations of a basis is `⊤`. -/
theorem eq_top_of_elementary {n : Type*} [Fintype n] [DecidableEq n] (e : Module.Basis n F V)
    (H : Subgroup (V ≃ₗ[F] V))
    (hT : ∀ (i j : n) (hij : i ≠ j) (c : F),
      transvF (e.coord j) (c • e i) (by simp [Module.Basis.coord_apply, hij.symm]) ∈ H)
    (hD : ∀ (i : n) (lam : F) (hlam : lam ≠ 0), dilF (e.coord i) (e i) (by simp) lam hlam ∈ H) :
    H = ⊤ := by
  classical
  have hP1 : MatIn e H 1 :=
    ⟨1, H.one_mem, by rw [LinearEquiv.coe_toLinearMap_one, LinearMap.toMatrix_id]⟩
  -- the coordinate dilations
  have hdil : ∀ (i : n) (lam : F), lam ≠ 0 →
      MatIn e H (Matrix.diagonal (Function.update (fun _ => (1 : F)) i lam)) := by
    intro i lam hlam
    refine ⟨_, hD i lam hlam, ?_⟩
    ext a b
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, dilF_apply]
    rcases eq_or_ne a b with rfl | hab
    · rcases eq_or_ne a i with rfl | hai
      · simp
      · simp [Ne.symm hai, hai]
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hab]
      · simp [hab, hbi]
  -- the elementary transvections
  have htr : ∀ t : Matrix.TransvectionStruct n F, MatIn e H t.toMatrix := by
    rintro ⟨i, j, hij, c⟩
    refine ⟨_, hT i j hij c, ?_⟩
    ext a b
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, transvF_apply]
    simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    rcases eq_or_ne b j with rfl | hbj
    · rcases eq_or_ne a b with rfl | hab
      · simp [hij]
      · rcases eq_or_ne a i with rfl | hai
        · simp [hab]
        · simp [hab, hai, Ne.symm hai]
    · rcases eq_or_ne a b with rfl | hab
      · simp [Ne.symm hbj]
      · simp [hab, Ne.symm hbj]
  -- the invertible diagonal matrices
  have hdiag : ∀ D : n → F, (Matrix.diagonal D).det ≠ 0 → MatIn e H (Matrix.diagonal D) := by
    intro D hD0
    rw [Matrix.det_diagonal] at hD0
    have hDne : ∀ k, D k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mp hD0 k (Finset.mem_univ k)
    have key : ∀ s : Finset n, ∀ D : n → F, (∀ k, D k ≠ 0) → (∀ k, k ∉ s → D k = 1) →
        MatIn e H (Matrix.diagonal D) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro D _ h1
        have hD1 : D = fun _ => 1 := funext fun k => h1 k (Finset.notMem_empty k)
        rw [hD1, Matrix.diagonal_one]
        exact hP1
      | insert a s ha ih =>
        intro D hD h1
        have hD' : MatIn e H (Matrix.diagonal (Function.update D a 1)) := by
          refine ih _ (fun k => ?_) (fun k hk => ?_)
          · rcases eq_or_ne k a with rfl | hka
            · simp
            · rw [Function.update_of_ne hka]
              exact hD k
          · rcases eq_or_ne k a with rfl | hka
            · simp
            · rw [Function.update_of_ne hka]
              exact h1 k (by simp [hka, hk])
        have hsplit : Matrix.diagonal D = Matrix.diagonal (Function.update D a 1) *
            Matrix.diagonal (Function.update (fun _ => (1 : F)) a (D a)) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext k
          rcases eq_or_ne k a with rfl | hka
          · simp
          · simp [Function.update_of_ne hka]
        rw [hsplit]
        exact matIn_mul hD' (hdil a (D a) (hD a))
    exact key Finset.univ D hDne (fun k hk => absurd (Finset.mem_univ k) hk)
  rw [eq_top_iff]
  intro g _
  have hdet : (LinearMap.toMatrix e e (g : V →ₗ[F] V)).det ≠ 0 :=
    (LinearEquiv.isUnit_det g e e).ne_zero
  obtain ⟨h, hh, hhg⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero (MatIn e H) _ hdet
    hdiag htr (fun A B _ _ hA hB => matIn_mul hA hB)
  have hhg' : h = g := LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix e e).injective hhg)
  rw [← hhg']
  exact hh

/-! ## Symplectic transvections and one family of dilations -/

section Symplectic

variable (B : LinearMap.BilinForm F V)

/-- `Sp(B)` is transitive on the pairs `(u, v)` with `B u v = 1`: there is a list of symplectic
transvections taking `(u, v)` to `(u', v')`. -/
theorem exists_pair_transv (hB : B.IsAlt) (hN : B.Nondegenerate) {u v u' v' : V} (h : B u v = 1)
    (h' : B u' v' = 1) :
    ∃ l : List (V × F), Symp.Gen.applyList B l u = u' ∧ Symp.Gen.applyList B l v = v' := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h
  have hu' : u' ≠ 0 := by
    rintro rfl
    simp at h'
  obtain ⟨l₁, -, -, hl₁⟩ := Symp.Gen.exists_list_transv hB hN hu hu'
  have h₁ : B u' (Symp.Gen.applyList B l₁ v) = 1 := by
    rw [← hl₁, Symp.Gen.form_applyList hB, h]
  -- the transvections along vectors orthogonal to `u'` fix `u'`
  have hfix : ∀ (w : V) (a : F), B u' w = 0 → Symp.Gen.transv B w a u' = u' := by
    intro w a hw
    rw [Symp.Gen.transv_apply, hw, mul_zero, zero_smul, add_zero]
  obtain ⟨l₂, hl₂u, hl₂v⟩ : ∃ l₂ : List (V × F), Symp.Gen.applyList B l₂ u' = u' ∧
      Symp.Gen.applyList B l₂ (Symp.Gen.applyList B l₁ v) = v' := by
    generalize Symp.Gen.applyList B l₁ v = v₁ at h₁ ⊢
    by_cases hc : B v₁ v' = 0
    · -- go through `v₁ + u'`
      have h1 : B v₁ (v₁ + u') ≠ 0 := by
        rw [map_add, hB.self_eq_zero, zero_add, ← hB.neg_eq u' v₁, h₁]
        exact neg_ne_zero.mpr one_ne_zero
      have h2 : B (v₁ + u') v' ≠ 0 := by
        rw [LinearMap.map_add₂, hc, zero_add, h']
        exact one_ne_zero
      have o1 : B u' (v₁ + u' - v₁) = 0 := by
        rw [add_sub_cancel_left, hB.self_eq_zero]
      have o2 : B u' (v' - (v₁ + u')) = 0 := by
        rw [map_sub, map_add, h', h₁, hB.self_eq_zero, add_zero, sub_self]
      refine ⟨[(v₁ + u' - v₁, (B v₁ (v₁ + u'))⁻¹), (v' - (v₁ + u'), (B (v₁ + u') v')⁻¹)], ?_, ?_⟩
      · simp only [Symp.Gen.applyList_cons, Symp.Gen.applyList_nil]
        rw [hfix _ _ o1, hfix _ _ o2]
      · simp only [Symp.Gen.applyList_cons, Symp.Gen.applyList_nil]
        rw [Symp.Gen.transv_sub_inv hB h1, Symp.Gen.transv_sub_inv hB h2]
    · have o : B u' (v' - v₁) = 0 := by
        rw [map_sub, h', h₁, sub_self]
      refine ⟨[(v' - v₁, (B v₁ v')⁻¹)], ?_, ?_⟩
      · simp only [Symp.Gen.applyList_cons, Symp.Gen.applyList_nil]
        exact hfix _ _ o
      · simp only [Symp.Gen.applyList_cons, Symp.Gen.applyList_nil]
        exact Symp.Gen.transv_sub_inv hB hc
  exact ⟨l₁ ++ l₂, by rw [Symp.Gen.applyList_append, hl₁, hl₂u],
    by rw [Symp.Gen.applyList_append, hl₂v]⟩

/-- Theorem 6.19, step (3): over a field with an element `λ ∉ {0, 1}`, a subgroup of `GL(V)` (`V` finite
dimensional) that contains every symplectic transvection of `B` and every dilation `D(u₀, v₀^⊥, λ)` for
one pair with `B(u₀, v₀) = 1` is `GL(V)`. -/
theorem eq_top_of_symplectic [FiniteDimensional F V] (hB : B.IsAlt) (hN : B.Nondegenerate)
    (H : Subgroup (V ≃ₗ[F] V)) (hT : ∀ (v : V) (a : F), Symp.Gen.transvEquiv hB v a ∈ H)
    (u₀ v₀ : V) (h₀ : B u₀ v₀ = 1)
    (hD : ∀ (lam : F) (hlam : lam ≠ 0), dilF (B.flip v₀) u₀ (by simpa using h₀) lam hlam ∈ H)
    (hF : ∃ lam : F, lam ≠ 0 ∧ lam ≠ 1) : H = ⊤ := by
  classical
  have hfl : ∀ a b : V, B.flip a b = B b a := fun a b => rfl
  -- the products of symplectic transvections lie in `H`
  have hlist : ∀ l : List (V × F), ∃ S ∈ H, ∀ x, S x = Symp.Gen.applyList B l x := by
    intro l
    induction l with
    | nil => exact ⟨1, H.one_mem, fun x => rfl⟩
    | cons p l ih =>
      obtain ⟨S, hS, hSx⟩ := ih
      refine ⟨S * Symp.Gen.transvEquiv hB p.1 p.2, H.mul_mem hS (hT p.1 p.2), fun x => ?_⟩
      rw [LinearEquiv.mul_apply, hSx, Symp.Gen.transvEquiv_apply, Symp.Gen.applyList_cons]
  -- (a) every dilation `D(u, v^⊥, λ)` with `B u v = 1` lies in `H`
  have hDall : ∀ (u v : V) (huv : B u v = 1) (lam : F) (hlam : lam ≠ 0),
      dilF (B.flip v) u (by simpa using huv) lam hlam ∈ H := by
    intro u v huv lam hlam
    obtain ⟨l, hlu, hlv⟩ := exists_pair_transv B hB hN h₀ huv
    obtain ⟨S, hS, hSx⟩ := hlist l
    have hcomm : dilF (B.flip v) u (by simpa using huv) lam hlam * S =
        S * dilF (B.flip v₀) u₀ (by simpa using h₀) lam hlam := by
      refine LinearEquiv.ext fun x => ?_
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, dilF_apply, dilF_apply, map_add, map_smul,
        hSx u₀, hlu, hfl, hfl, ← hlv, hSx x,
        Symp.Gen.form_applyList hB]
    rw [eq_mul_inv_of_mul_eq hcomm]
    exact H.mul_mem (H.mul_mem hS (hD lam hlam)) (H.inv_mem hS)
  -- (b) the elementary transvections and dilations of a basis lie in `H`
  obtain ⟨lam, hlam0, hlam1⟩ := hF
  have h1lam : (1 : F) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
  have e : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  have hdual : ∀ j, ∃ w : V, ∀ x, B x w = e.coord j x := by
    intro j
    refine ⟨(LinearMap.BilinForm.toDual B.flip (LinearMap.BilinForm.Nondegenerate.flip hN)).symm
      (e.coord j), fun x => ?_⟩
    have := LinearMap.BilinForm.apply_toDual_symm_apply (B := B.flip)
      (hB := LinearMap.BilinForm.Nondegenerate.flip hN) (e.coord j) x
    rwa [hfl] at this
  choose w hw using hdual
  have hflip : ∀ j, B.flip (w j) = e.coord j := fun j =>
    LinearMap.ext fun x => by rw [hfl, hw]
  refine eq_top_of_elementary e H ?_ ?_
  · intro i j hij c
    have hu : B (e j) (w j) = 1 := by
      rw [hw]
      simp
    have hu' : B (e j + (c / (1 - lam)) • e i) (w j) = 1 := by
      rw [hw]
      simp [hij]
    have hmem := H.mul_mem (hDall _ _ hu' lam⁻¹ (inv_ne_zero hlam0)) (hDall _ _ hu lam hlam0)
    convert hmem using 1
    refine LinearEquiv.ext fun x => ?_
    rw [dilF_mul_dilF, transvF_apply, hflip, add_sub_cancel_left, smul_smul, smul_smul]
    have hsc : (1 - lam) * e.coord j x * (c / (1 - lam)) = e.coord j x * c := by
      linear_combination (e.coord j x * c) * mul_inv_cancel₀ h1lam
    rw [hsc]
  · intro i mu hmu
    have hu : B (e i) (w i) = 1 := by
      rw [hw]
      simp
    convert hDall _ _ hu mu hmu using 1
    refine LinearEquiv.ext fun x => ?_
    rw [dilF_apply, dilF_apply, hflip]

end Symplectic

/-! ## The affine group -/

section Affine

variable (W : Type*) [AddCommGroup W] [Module F W]

/-- The affine group `{g ∈ GL(F × W) | (g (t, w)).1 = t}` (`A_K` of Lemma 6.16, with `F = Λ/W ⊗ F_p`). -/
def affGrp : Subgroup ((F × W) ≃ₗ[F] (F × W)) where
  carrier := {g | ∀ x : F × W, (g x).1 = x.1}
  mul_mem' := by
    intro a b ha hb x
    rw [LinearEquiv.mul_apply, ha (b x), hb x]
  one_mem' := by
    intro x
    rfl
  inv_mem' := by
    intro g hg x
    have h := hg (g⁻¹ x)
    rw [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h
    rw [LinearEquiv.coe_inv]
    exact h.symm

variable {W}

/-- `(t, w) ↦ (t, A w)`. -/
def extL (A : W ≃ₗ[F] W) : (F × W) ≃ₗ[F] (F × W) :=
  LinearEquiv.prodCongr (LinearEquiv.refl F F) A

@[simp] theorem extL_apply (A : W ≃ₗ[F] W) (x : F × W) : extL A x = (x.1, A x.2) := rfl

/-- The linear map `(t, w) ↦ (t, w + t • u)` (the underlying map of `transL`). -/
def transLin (u : W) : (F × W) →ₗ[F] (F × W) :=
  (LinearMap.fst F F W).prod (LinearMap.snd F F W + (LinearMap.fst F F W).smulRight u)

@[simp] theorem transLin_apply (u : W) (x : F × W) : transLin u x = (x.1, x.2 + x.1 • u) := rfl

/-- The translation `(t, w) ↦ (t, w + t • u)`. -/
def transL (u : W) : (F × W) ≃ₗ[F] (F × W) :=
  LinearEquiv.ofLinear (transLin u) (transLin (-u))
    (LinearMap.ext fun x => by simp)
    (LinearMap.ext fun x => by simp)

@[simp] theorem transL_apply (u : W) (x : F × W) : transL u x = (x.1, x.2 + x.1 • u) := by
  rfl

/-- Every nonzero vector of a finite-dimensional space is moved to every other by some `A ∈ GL(W)`. -/
theorem exists_equiv_apply_eq [FiniteDimensional F W] {u v : W} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : W ≃ₗ[F] W, A u = v := by
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton F W u hu).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F W v hv))
  refine ⟨g, ?_⟩
  have h1 : (LinearEquiv.toSpanNonzeroSingleton F W u hu).symm
      ⟨u, Submodule.mem_span_singleton_self u⟩ = 1 :=
    LinearEquiv.coord_self F W u hu
  have h := hg ⟨u, Submodule.mem_span_singleton_self u⟩
  rw [LinearEquiv.trans_apply, h1, LinearEquiv.toSpanNonzeroSingleton_apply] at h
  simpa using h.symm

/-- Theorem 6.19, step (4): a subgroup containing `extL A` for every `A` and one translation `transL u₀`
(`u₀ ≠ 0`) contains the affine group. -/
theorem affGrp_le [FiniteDimensional F W] (H : Subgroup ((F × W) ≃ₗ[F] (F × W)))
    (hext : ∀ A : W ≃ₗ[F] W, extL A ∈ H) (u₀ : W) (hu₀ : u₀ ≠ 0) (htr : transL u₀ ∈ H) :
    affGrp W ≤ H := by
  -- all the translations lie in `H`
  have htrans : ∀ u : W, transL u ∈ H := by
    intro u
    by_cases hu : u = 0
    · have h1 : (transL u : (F × W) ≃ₗ[F] (F × W)) = 1 := LinearEquiv.ext fun x => by simp [hu]
      rw [h1]
      exact H.one_mem
    · obtain ⟨A, hA⟩ := exists_equiv_apply_eq (F := F) hu₀ hu
      have hcomm : transL (F := F) u * extL A = extL A * transL (F := F) u₀ :=
        LinearEquiv.ext fun x => by simp [hA]
      rw [eq_mul_inv_of_mul_eq hcomm]
      exact H.mul_mem (H.mul_mem (hext A) htr) (H.inv_mem (hext A))
  intro g hg
  have hg' : ∀ x : F × W, (g x).1 = x.1 := hg
  have hsymm : ∀ x : F × W, (g.symm x).1 = x.1 := (affGrp W).inv_mem hg
  have hA1 : ∀ w : W, (g ((0 : F), (g.symm ((0 : F), w)).2)).2 = w := by
    intro w
    have h0 : ((0 : F), (g.symm ((0 : F), w)).2) = g.symm ((0 : F), w) :=
      Prod.ext (hsymm ((0 : F), w)).symm rfl
    rw [h0, LinearEquiv.apply_symm_apply]
  have hA2 : ∀ w : W, (g.symm ((0 : F), (g ((0 : F), w)).2)).2 = w := by
    intro w
    have h0 : ((0 : F), (g ((0 : F), w)).2) = g ((0 : F), w) :=
      Prod.ext (hg' ((0 : F), w)).symm rfl
    rw [h0, LinearEquiv.symm_apply_apply]
  -- the linear part `w ↦ (g (0, w)).2` of `g`
  let A : W ≃ₗ[F] W := LinearEquiv.ofLinear
    ((LinearMap.snd F F W).comp ((g : (F × W) →ₗ[F] (F × W)).comp (LinearMap.inr F F W)))
    ((LinearMap.snd F F W).comp ((g.symm : (F × W) →ₗ[F] (F × W)).comp (LinearMap.inr F F W)))
    (LinearMap.ext hA1) (LinearMap.ext hA2)
  have hA : ∀ w : W, A w = (g ((0 : F), w)).2 := fun w => rfl
  have hgeq : g = transL (g ((1 : F), (0 : W))).2 * extL A := by
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨t, w⟩ := x
    show g (t, w) = (t, A w + t • (g ((1 : F), (0 : W))).2)
    have hx : ((t, w) : F × W) = t • ((1 : F), (0 : W)) + ((0 : F), w) := by
      ext <;> simp
    refine Prod.ext (hg' (t, w)) ?_
    show (g (t, w)).2 = A w + t • (g ((1 : F), (0 : W))).2
    rw [hA w, hx, map_add, map_smul, Prod.snd_add, Prod.smul_snd, add_comm]
  rw [hgeq]
  exact H.mul_mem (htrans _) (hext A)

end Affine

end LogShellEdge.GenGL
