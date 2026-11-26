import LogShellEdge.Level
import LogShellEdge.GenGL

/-!
# The image of `Γ_K` in `GL(Λ/pΛ)`: the common part of §6.6

`ModPModel p V d` is the model of §6.6 (`K/ℚ_p` of degree `d` with `μ_p ⊄ K`, not necessarily small): the
group `Γ`, a `ℤ_p`-basis `y` of `Λ` (Lemma 3.2), the trace form `τ` with `ker τ` spanned by the `yᵢ`,
`i ≠ i_*` ([Kondo, Theorem 1.3], Lemma 3.4), and (Γ1), (Γ2).

* `Realizes M gb`: `gb` is the reduction modulo `p` of an element of `Γ`; `M.image` is the image of `Γ` in
  `GL(Λ/pΛ)`, `Λ/pΛ = 𝔽_p^d` (`exists_reduction`: every element of `Γ` has a reduction).
* `affK i`: the affine group `A_K` of Lemma 6.16 (the linear automorphisms of `𝔽_p^d` that keep the
  coordinate `i = i_*`); `image_le_affK` is the inclusion `Im Γ_K ⊆ A_K`.
* `lemma616`, `mem_affK_of_tau`: Lemma 6.16 (the image of `T_K` is `A_K`).
* `affK_invariant`: the `A_K`-invariant subspaces of `𝔽_p^d` are `0`, `W/pW` and `𝔽_p^d`.
* `stable_lattices`: if `A_K ⊆ Im Γ_K`, the lattices `pΛ ⊆ L ⊆ Λ` stable under `Γ` are `pΛ`, `W + pΛ`, `Λ`
  (Corollary 6.23).
* `rd_apply_of_basis`, `rd_liftS_sum`: from congruences modulo `p^sΛ` on the basis to the action on
  `Λ/pΛ` (used to pass from `LogShellEdge.Level` to the mod `p` statements).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace LogShellEdge

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-! ## From congruences modulo `p^sΛ` to `Λ/pΛ` -/

section Conv

variable {ι : Type} [Fintype ι] [DecidableEq ι] (y : Module.Basis ι ℚ_[p] V)

theorem rd_eq_of_congrPow {s : ℕ} (hs : 1 ≤ s) {x x' : V} (hx : Integ y x) (hx' : Integ y x')
    (h : CongrPow y s x x') : rd y x = rd y x' := by
  rw [rd_eq_iff y hx hx']
  intro i
  exact (h i).trans (pow_le_of_le_one (norm_nonneg _) norm_p_lt_one'.le (by omega))

theorem integ_liftS_sum {n : ℕ} (c : ι → ZMod n) : Integ y (∑ j, liftS p (c j) • y j) := by
  intro i
  rw [y.repr_sum_self]
  exact norm_natCast_le_one _

theorem rd_liftS_sum {n : ℕ} [NeZero n] (hpn : p ∣ n) (c : ι → ZMod n) :
    rd y (∑ j, liftS p (c j) • y j) = fun j => ZMod.castHom hpn (ZMod p) (c j) := by
  funext j
  rw [rd_apply, y.repr_sum_self, ZMod.castHom_apply, ZMod.cast_eq_val]
  exact red_natCast _

/-- The action on `Λ/pΛ` of a map given modulo `p^sΛ` on the basis. -/
theorem rd_apply_of_basis (φ : V ≃ₗ[ℚ_[p]] V) {s : ℕ} (hs : 1 ≤ s) (v : ι → V)
    (hv : ∀ i, Integ y (v i)) (h : ∀ i, CongrPow y s (φ (y i)) (v i)) (x : V) (hx : Integ y x) :
    rd y (φ x) = ∑ i, rd y x i • rd y (v i) := by
  have hφi : ∀ i, Integ y (φ (y i)) := by
    intro i j
    have h2 : ‖y.repr (φ (y i) - v i) j‖ ≤ 1 :=
      (h i j).trans (pow_le_one₀ (norm_nonneg _) norm_p_lt_one'.le)
    have h3 : φ (y i) = (φ (y i) - v i) + v i := (sub_add_cancel _ _).symm
    rw [h3, map_add, Finsupp.add_apply]
    exact norm_add_le_one h2 (hv i j)
  have hrd : ∀ i, rd y (φ (y i)) = rd y (v i) := fun i =>
    rd_eq_of_congrPow y hs (hφi i) (hv i) (h i)
  funext j
  have e : φ x = ∑ i, y.repr x i • φ (y i) := apply_eq_sum y (φ : V →ₗ[ℚ_[p]] V) x
  have e2 : y.repr (φ x) j = ∑ i, y.repr x i * y.repr (φ (y i)) j := by
    rw [e, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [rd_apply, e2, red_sum _ _ (fun i _ => norm_mul_le_one (hx i) (hφi i j)), Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [red_mul (hx i) (hφi i j), Pi.smul_apply, smul_eq_mul, ← hrd i]
  rfl

end Conv

/-! ## Reduction modulo `p` of maps preserving `Λ` -/

section Red

variable {ι : Type} [Fintype ι] [DecidableEq ι] (y : Module.Basis ι ℚ_[p] V)

/-- A linear automorphism preserving `Λ` preserves `pΛ`. -/
private theorem preserves_p (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x)) {z : V}
    (hz : ∀ i, ‖y.repr z i‖ ≤ ‖(p : ℚ_[p])‖) : ∀ i, ‖y.repr (γ z) i‖ ≤ ‖(p : ℚ_[p])‖ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
  have hpn : 0 < ‖(p : ℚ_[p])‖ := norm_p_pos
  have hz' : Integ y ((p : ℚ_[p])⁻¹ • z) := by
    intro i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpn, mul_one]
    exact hz i
  have e : z = (p : ℚ_[p]) • ((p : ℚ_[p])⁻¹ • z) := by
    rw [smul_smul, mul_inv_cancel₀ hp0, one_smul]
  intro i
  rw [e, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hγ _ hz' i)

/-- A linear automorphism preserving `Λ` acts on `Λ/pΛ`. -/
private theorem rd_map_eq (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x)) {x x' : V}
    (hx : Integ y x) (hx' : Integ y x') (h : rd y x = rd y x') : rd y (γ x) = rd y (γ x') := by
  rw [rd_eq_iff y hx hx'] at h
  rw [rd_eq_iff y (hγ x hx) (hγ x' hx'), ← map_sub]
  exact preserves_p y γ hγ h

/-- The reduction modulo `p` of a linear automorphism preserving `Λ`. -/
private def redL (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x)) :
    (ι → ZMod p) →ₗ[ZMod p] (ι → ZMod p) where
  toFun c := rd y (γ (liftV y c))
  map_add' c c' := by
    show rd y (γ (liftV y (c + c'))) = rd y (γ (liftV y c)) + rd y (γ (liftV y c'))
    have h : rd y (liftV y (c + c')) = rd y (liftV y c + liftV y c') := by
      rw [rd_add y (integ_liftV y c) (integ_liftV y c'), rd_liftV, rd_liftV, rd_liftV]
    rw [rd_map_eq y γ hγ (integ_liftV y _) (integ_add y (integ_liftV y c) (integ_liftV y c')) h,
      map_add, rd_add y (hγ _ (integ_liftV y c)) (hγ _ (integ_liftV y c'))]
  map_smul' a c := by
    show rd y (γ (liftV y (a • c))) = a • rd y (γ (liftV y c))
    have ha : ‖(((a.val : ℕ) : ℚ_[p]))‖ ≤ 1 := norm_natCast_le_one _
    have h : rd y (liftV y (a • c)) = rd y ((((a.val : ℕ) : ℚ_[p])) • liftV y c) := by
      rw [rd_smul y ha (integ_liftV y c), rd_liftV, rd_liftV, red_natCast_val]
    rw [rd_map_eq y γ hγ (integ_liftV y _) (integ_smul y ha (integ_liftV y c)) h, map_smul,
      rd_smul y ha (hγ _ (integ_liftV y c)), red_natCast_val]

private theorem redL_apply (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x)) (c : ι → ZMod p) :
    redL y γ hγ c = rd y (γ (liftV y c)) := rfl

private theorem redL_spec (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x)) {x : V}
    (hx : Integ y x) : rd y (γ x) = redL y γ hγ (rd y x) := by
  rw [redL_apply]
  exact rd_map_eq y γ hγ hx (integ_liftV y _) (rd_liftV y _).symm

/-- The reduction modulo `p` of a linear automorphism `γ` with `γ(Λ) ⊆ Λ` and `γ⁻¹(Λ) ⊆ Λ`. -/
private def redE (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x))
    (hγ' : ∀ x, Integ y x → Integ y (γ.symm x)) : (ι → ZMod p) ≃ₗ[ZMod p] (ι → ZMod p) :=
  LinearEquiv.ofLinear (redL y γ hγ) (redL y γ.symm hγ')
    (by
      refine LinearMap.ext fun c => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, redL_apply y γ.symm,
        ← redL_spec y γ hγ (hγ' _ (integ_liftV y c)), LinearEquiv.apply_symm_apply, rd_liftV])
    (by
      refine LinearMap.ext fun c => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, redL_apply y γ,
        ← redL_spec y γ.symm hγ' (hγ _ (integ_liftV y c)), LinearEquiv.symm_apply_apply, rd_liftV])

private theorem redE_spec (γ : V ≃ₗ[ℚ_[p]] V) (hγ : ∀ x, Integ y x → Integ y (γ x))
    (hγ' : ∀ x, Integ y x → Integ y (γ.symm x)) {x : V} (hx : Integ y x) :
    rd y (γ x) = redE y γ hγ hγ' (rd y x) :=
  redL_spec y γ hγ hx

end Red

/-! ## The model -/

/-- The data of §6.6 for `K/ℚ_p` of degree `d` with `μ_p ⊄ K`. -/
structure ModPModel (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] (d : ℕ) where
  /-- the group `Γ_K` of the maps `α₊` (Section 2.2) -/
  Γ : Subgroup (V ≃ₗ[ℚ_[p]] V)
  /-- `y i = log rec⁻¹(x_{i+1})`, a `ℤ_p`-basis of `Λ` (Lemma 3.2) -/
  y : Module.Basis (Fin d) ℚ_[p] V
  /-- the trace `Tr_{K/ℚ_p}` (any nonzero multiple) -/
  τ : V →ₗ[ℚ_[p]] ℚ_[p]
  /-- the index of `y_*` (Lemma 3.4: `y₁` in odd degree, `y₂` in even degree) -/
  istar : Fin d
  /-- (Γ1): `γ(Λ) ⊆ Λ` -/
  hΓ1 : ∀ γ ∈ Γ, ∀ x, Integ y x → Integ y (γ x)
  /-- (Γ2): `Tr ∘ γ = Tr` ([HN, Lemma 2.3(ii)], Proposition 2.3) -/
  hΓ2 : ∀ γ ∈ Γ, ∀ x, τ (γ x) = τ x
  /-- [Kondo, Theorem 1.3] (Lemma 3.4): `Tr(yᵢ) = 0` for `i ≠ i_*` -/
  hker : ∀ i, i ≠ istar → τ (y i) = 0
  /-- Lemma 3.4: `Tr(y_*) ≠ 0` -/
  hτ : τ (y istar) ≠ 0

/-- The affine group `A_K = Hom(Λ/W, W/pW) ⋊ GL(W/pW)` (Lemma 6.16), as the linear automorphisms of
`Λ/pΛ = 𝔽_p^d` that keep the coordinate `i = i_*` (`W/pW` is `{c | c i = 0}`). -/
def affK {d : ℕ} (i : Fin d) : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) where
  carrier := {gb | ∀ c, gb c i = c i}
  mul_mem' := by
    intro a b ha hb c
    rw [LinearEquiv.mul_apply, ha, hb]
  one_mem' := by
    intro c
    rfl
  inv_mem' := by
    intro a ha c
    have h1 := ha (a⁻¹ c)
    have h2 : a (a⁻¹ c) = c := by simp
    rw [h2] at h1
    exact h1.symm

private theorem mem_affK_iff {d : ℕ} (i : Fin d) (gb : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) :
    gb ∈ affK i ↔ ∀ c, gb c i = c i := Iff.rfl

/-- `W/pW = {c | c i = 0}`. -/
def wbar {d : ℕ} (i : Fin d) : Submodule (ZMod p) (Fin d → ZMod p) :=
  LinearMap.ker (LinearMap.proj i)

private theorem mem_wbar_iff {d : ℕ} (i : Fin d) (c : Fin d → ZMod p) : c ∈ wbar i ↔ c i = 0 := by
  rw [wbar, LinearMap.mem_ker, LinearMap.proj_apply]

/-- The shear `c ↦ c + c j • v` (`v j = 0`), with inverse `c ↦ c - c j • v`. -/
private def shearE {d : ℕ} (j : Fin d) (v : Fin d → ZMod p) (hv : v j = 0) :
    (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) where
  toFun c := c + c j • v
  invFun c := c - c j • v
  map_add' c c' := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv c := by
    simp [hv]
  right_inv c := by
    simp [hv]

private theorem shearE_apply {d : ℕ} (j : Fin d) (v : Fin d → ZMod p) (hv : v j = 0) (c : Fin d → ZMod p) :
    shearE j v hv c = c + c j • v := rfl

private theorem shearE_mem {d : ℕ} (i j : Fin d) (v : Fin d → ZMod p) (hv : v j = 0) (hvi : v i = 0) :
    shearE j v hv ∈ affK i := by
  rw [mem_affK_iff]
  intro c
  rw [shearE_apply, Pi.add_apply, Pi.smul_apply, hvi, smul_zero, add_zero]

/-- The `A_K`-invariant subspaces of `𝔽_p^d` are `0`, `W/pW` and `𝔽_p^d` (used in Corollary 6.23). -/
theorem affK_invariant {d : ℕ} (i : Fin d) (U : Submodule (ZMod p) (Fin d → ZMod p))
    (hU : ∀ gb ∈ (affK i : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))), ∀ u ∈ U, gb u ∈ U) :
    U = ⊥ ∨ U = wbar i ∨ U = ⊤ := by
  have key : ∀ u ∈ U, ∀ (j : Fin d) (v : Fin d → ZMod p), v j = 0 → v i = 0 → u j • v ∈ U := by
    intro u hu j v hv hvi
    have h1 := hU (shearE j v hv) (shearE_mem i j v hv hvi) u hu
    rw [shearE_apply] at h1
    have h2 := U.sub_mem h1 hu
    rwa [add_sub_cancel_left] at h2
  have unsmul : ∀ (a : ZMod p) (v : Fin d → ZMod p), a ≠ 0 → a • v ∈ U → v ∈ U := by
    intro a v ha hv
    have := U.smul_mem a⁻¹ hv
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  by_cases hA : ∃ u ∈ U, u i ≠ 0
  · right; right
    obtain ⟨u, hu, hui⟩ := hA
    have hW : ∀ w : Fin d → ZMod p, w i = 0 → w ∈ U := fun w hw =>
      unsmul (u i) w hui (key u hu i w hw hw)
    rw [eq_top_iff]
    intro c _
    have e : c = (c - (c i / u i) • u) + (c i / u i) • u := (sub_add_cancel _ _).symm
    rw [e]
    refine U.add_mem (hW _ ?_) (U.smul_mem _ hu)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hui, sub_self]
  · push Not at hA
    by_cases hB : U = ⊥
    · left; exact hB
    · right; left
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hu0 (funext hcon)
      have hui : u i = 0 := hA u hu
      apply le_antisymm
      · intro c hc
        rw [mem_wbar_iff]
        exact hA c hc
      · intro w hw
        rw [mem_wbar_iff] at hw
        have hvj : (w - (w j / u j) • u) j = 0 := by
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]
        have hvi : (w - (w j / u j) • u) i = 0 := by
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hui, mul_zero, hw, sub_zero]
        have h2 : w - (w j / u j) • u ∈ U :=
          unsmul (u j) _ hj (key u hu j _ hvj hvi)
        have e : w = (w - (w j / u j) • u) + (w j / u j) • u := (sub_add_cancel _ _).symm
        rw [e]
        exact U.add_mem h2 (U.smul_mem _ hu)

/-- The lattice `Λ`. -/
def lattL {ι : Type} [Fintype ι] [DecidableEq ι] (y : Module.Basis ι ℚ_[p] V) : Submodule ℤ_[p] V where
  carrier := {x | Integ y x}
  add_mem' := by
    intro a b ha hb
    exact integ_add y ha hb
  zero_mem' := integ_zero y
  smul_mem' := by
    intro t x hx
    exact integ_zsmul y t hx

/-- The lattice `pΛ`. -/
def lattP {ι : Type} [Fintype ι] [DecidableEq ι] (y : Module.Basis ι ℚ_[p] V) : Submodule ℤ_[p] V where
  carrier := {x | ∀ i, ‖y.repr x i‖ ≤ ‖(p : ℚ_[p])‖}
  add_mem' := by
    intro a b ha hb i
    rw [map_add, Finsupp.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i))
  zero_mem' := by
    intro i
    rw [map_zero, Finsupp.zero_apply, norm_zero]
    exact norm_nonneg _
  smul_mem' := by
    intro t x hx i
    rw [zpS_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2).trans (hx i)

/-- The lattice `W = Λ ∩ ker Tr` (in coordinates: the coordinate `i_*` is `0`; see `ModPModel.mem_lattW_iff`). -/
def lattW {ι : Type} [Fintype ι] [DecidableEq ι] (y : Module.Basis ι ℚ_[p] V) (i : ι) :
    Submodule ℤ_[p] V where
  carrier := {x | Integ y x ∧ y.repr x i = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨integ_add y ha1 hb1, by rw [map_add, Finsupp.add_apply, ha2, hb2, add_zero]⟩
  zero_mem' := ⟨integ_zero y, by rw [map_zero, Finsupp.zero_apply]⟩
  smul_mem' := by
    rintro t x ⟨hx1, hx2⟩
    exact ⟨integ_zsmul y t hx1, by rw [zpS_smul, map_smul, Finsupp.smul_apply, hx2, smul_zero]⟩

namespace ModPModel

variable {d : ℕ} (M : ModPModel p V d)

/-- `τ x = x_{i_*} τ(y_*)`. -/
private theorem tau_eq (x : V) : M.τ x = M.y.repr x M.istar * M.τ (M.y M.istar) := by
  conv_lhs => rw [← M.y.sum_repr x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single M.istar]
  · intro j _ hj
    rw [M.hker j hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `W = Λ ∩ ker τ`. -/
theorem mem_lattW_iff (x : V) : x ∈ lattW M.y M.istar ↔ Integ M.y x ∧ M.τ x = 0 := by
  show (Integ M.y x ∧ M.y.repr x M.istar = 0) ↔ _
  rw [M.tau_eq x, mul_eq_zero, or_iff_left M.hτ]

/-- `gb` is the reduction modulo `p` of an element of `Γ`. -/
def Realizes (gb : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) : Prop :=
  ∃ γ ∈ M.Γ, ∀ x, Integ M.y x → rd M.y (γ x) = gb (rd M.y x)

/-- Every element of `Γ` has a reduction modulo `p` (an automorphism of `Λ/pΛ`). -/
theorem exists_reduction {γ : V ≃ₗ[ℚ_[p]] V} (hγ : γ ∈ M.Γ) :
    ∃ gb : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p), ∀ x, Integ M.y x → rd M.y (γ x) = gb (rd M.y x) := by
  have h1 : ∀ x, Integ M.y x → Integ M.y (γ x) := M.hΓ1 γ hγ
  have h2 : ∀ x, Integ M.y x → Integ M.y (γ.symm x) := M.hΓ1 γ⁻¹ (M.Γ.inv_mem hγ)
  exact ⟨redE M.y γ h1 h2, fun x hx => redE_spec M.y γ h1 h2 hx⟩

/-- The image of `Γ_K` in `GL(Λ/pΛ)`. -/
def image : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) where
  carrier := {gb | M.Realizes gb}
  mul_mem' := by
    rintro a b ⟨γa, hγa, ha⟩ ⟨γb, hγb, hb⟩
    refine ⟨γa * γb, M.Γ.mul_mem hγa hγb, fun x hx => ?_⟩
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha _ (M.hΓ1 γb hγb x hx), hb x hx]
  one_mem' := ⟨1, M.Γ.one_mem, fun x _ => rfl⟩
  inv_mem' := by
    rintro a ⟨γ, hγ, ha⟩
    refine ⟨γ⁻¹, M.Γ.inv_mem hγ, fun x hx => ?_⟩
    show rd M.y (γ.symm x) = a.symm (rd M.y x)
    have hx' : Integ M.y (γ.symm x) := M.hΓ1 γ⁻¹ (M.Γ.inv_mem hγ) x hx
    have e := ha _ hx'
    rw [LinearEquiv.apply_symm_apply] at e
    rw [e, LinearEquiv.symm_apply_apply]

theorem mem_image_iff (gb : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) : gb ∈ M.image ↔ M.Realizes gb :=
  Iff.rfl

set_option linter.unusedVariables false in
/-- `T_K ⊆ A_K` (one half of Lemma 6.16): the reduction of a linear automorphism that preserves `Λ` and
the trace keeps the coordinate `i_*`. -/
theorem mem_affK_of_tau (γ : V ≃ₗ[ℚ_[p]] V) (hγ1 : ∀ x, Integ M.y x → Integ M.y (γ x))
    (hγ2 : ∀ x, M.τ (γ x) = M.τ x) (gb : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))
    (h : ∀ x, Integ M.y x → rd M.y (γ x) = gb (rd M.y x)) : gb ∈ affK M.istar := by
  rw [mem_affK_iff]
  intro c
  have e1 := h _ (integ_liftV M.y c)
  rw [rd_liftV] at e1
  have e2 : M.y.repr (γ (liftV M.y c)) M.istar = M.y.repr (liftV M.y c) M.istar := by
    have := hγ2 (liftV M.y c)
    rw [M.tau_eq (γ (liftV M.y c)), M.tau_eq (liftV M.y c)] at this
    exact mul_right_cancel₀ M.hτ this
  rw [← e1, rd_apply, e2, ← rd_apply, rd_liftV]

/-- `Im(Γ_K → GL(Λ/pΛ)) ⊆ A_K`. -/
theorem image_le_affK : M.image ≤ affK M.istar := by
  rintro gb ⟨γ, hγ, h⟩
  exact M.mem_affK_of_tau γ (M.hΓ1 γ hγ) (M.hΓ2 γ hγ) gb h

/-- Lemma 6.16, the other half: every element of `A_K` is the reduction of an element of
`T_K = {g ∈ GL(Λ) | Tr ∘ g = Tr}`. -/
theorem lemma616 (gb : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) (hgb : gb ∈ affK M.istar) :
    ∃ γ : V ≃ₗ[ℚ_[p]] V, (∀ x, Integ M.y x → Integ M.y (γ x)) ∧
      (∀ x, Integ M.y x → Integ M.y (γ.symm x)) ∧ (∀ x, M.τ (γ x) = M.τ x) ∧
      ∀ x, Integ M.y x → rd M.y (γ x) = gb (rd M.y x) := by
  -- the matrix of `gb` and its entrywise lift to `ℤ_p`
  set N : Matrix (Fin d) (Fin d) (ZMod p) :=
    LinearMap.toMatrix' (gb : (Fin d → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p)) with hN
  have hNv : ∀ c, N.mulVec c = gb c := fun c => LinearMap.toMatrix'_mulVec _ c
  have hNdet : IsUnit N.det := by
    rw [hN, LinearMap.det_toMatrix']
    exact gb.isUnit_det'
  set A : Matrix (Fin d) (Fin d) ℤ_[p] := Matrix.of fun j k => (((N j k).val : ℕ) : ℤ_[p]) with hA
  have hAN : PadicInt.toZMod.mapMatrix A = N := by
    ext j k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hA, Matrix.of_apply, toZMod_natCast_val]
  have hAdet : IsUnit A.det := by
    by_contra hcon
    have h1 : A.det ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
      exact hcon
    rw [RingHom.mem_ker, RingHom.map_det, hAN] at h1
    exact hNdet.ne_zero h1
  set B : Matrix (Fin d) (Fin d) ℤ_[p] := A⁻¹ with hB
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hAdet
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hAdet
  -- the lifts as matrices over `ℚ_p`
  set At : Matrix (Fin d) (Fin d) ℚ_[p] := A.map PadicInt.Coe.ringHom with hAt
  set Bt : Matrix (Fin d) (Fin d) ℚ_[p] := B.map PadicInt.Coe.ringHom with hBt
  have hABt : At * Bt = 1 := by
    rw [hAt, hBt, ← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hBAt : Bt * At = 1 := by
    rw [hAt, hBt, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hAt_apply : ∀ j k, At j k = (((N j k).val : ℕ) : ℚ_[p]) := fun j k => rfl
  have hAt_le : ∀ j k, ‖At j k‖ ≤ 1 := fun j k => (A j k).2
  have hBt_le : ∀ j k, ‖Bt j k‖ ≤ 1 := fun j k => (B j k).2
  let γ : V ≃ₗ[ℚ_[p]] V := Matrix.toLinOfInv M.y M.y hABt hBAt
  have hγ : ∀ x, ⇑(M.y.repr (γ x)) = At.mulVec ⇑(M.y.repr x) := fun x =>
    Matrix.repr_toLin M.y M.y At x
  have hγs : ∀ x, ⇑(M.y.repr (γ.symm x)) = Bt.mulVec ⇑(M.y.repr x) := fun x =>
    Matrix.repr_toLin M.y M.y Bt x
  have hint : ∀ C : Matrix (Fin d) (Fin d) ℚ_[p], (∀ j k, ‖C j k‖ ≤ 1) →
      ∀ v : Fin d → ℚ_[p], (∀ k, ‖v k‖ ≤ 1) → ∀ j, ‖(C.mulVec v) j‖ ≤ 1 := by
    intro C hC v hv j
    simp only [Matrix.mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun k _ => norm_mul_le_one (hC j k) (hv k))
  have hγ1 : ∀ x, Integ M.y x → Integ M.y (γ x) := by
    intro x hx j
    rw [hγ x]
    exact hint At hAt_le _ hx j
  have hγ1' : ∀ x, Integ M.y x → Integ M.y (γ.symm x) := by
    intro x hx j
    rw [hγs x]
    exact hint Bt hBt_le _ hx j
  -- the row `i_*` of the lift is the row `i_*` of the identity
  have hrow : ∀ k, At M.istar k = if k = M.istar then 1 else 0 := by
    intro k
    have h1 : N M.istar k = gb (Pi.single k 1) M.istar := LinearMap.toMatrix'_apply _ _ _
    have h2 : gb (Pi.single k 1) M.istar = (Pi.single k 1 : Fin d → ZMod p) M.istar :=
      (mem_affK_iff _ _).1 hgb _
    rw [hAt_apply, h1, h2, Pi.single_apply]
    by_cases hk : k = M.istar
    · rw [if_pos hk.symm, if_pos hk, ZMod.val_one, Nat.cast_one]
    · rw [if_neg (fun h => hk h.symm), if_neg hk, ZMod.val_zero, Nat.cast_zero]
  have hγistar : ∀ x, M.y.repr (γ x) M.istar = M.y.repr x M.istar := by
    intro x
    rw [hγ x]
    simp only [Matrix.mulVec, dotProduct, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hγτ : ∀ x, M.τ (γ x) = M.τ x := by
    intro x
    rw [M.tau_eq (γ x), M.tau_eq x, hγistar x]
  have hγrd : ∀ x, Integ M.y x → rd M.y (γ x) = gb (rd M.y x) := by
    intro x hx
    funext j
    rw [← hNv, rd_apply, hγ x]
    simp only [Matrix.mulVec, dotProduct]
    rw [red_sum _ _ (fun k _ => norm_mul_le_one (hAt_le j k) (hx k))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [red_mul (hAt_le j k) (hx k), hAt_apply, red_natCast_val]
    rfl
  exact ⟨γ, hγ1, hγ1', hγτ, hγrd⟩

/-- Corollary 6.23 (from `A_K ⊆ Im Γ_K`): the lattices `pΛ ⊆ L ⊆ Λ` stable under `Γ` are `pΛ`,
`W + pΛ` and `Λ`. -/
theorem stable_lattices (himg : affK M.istar ≤ M.image) (L : Submodule ℤ_[p] V)
    (h₁ : lattP M.y ≤ L) (h₂ : L ≤ lattL M.y) :
    (∀ γ ∈ M.Γ, ∀ x ∈ L, γ x ∈ L) ↔
      (L = lattP M.y ∨ L = lattW M.y M.istar ⊔ lattP M.y ∨ L = lattL M.y) := by
  constructor
  · intro hL
    have hI : ∀ x ∈ L, Integ M.y x := fun x hx => h₂ hx
    -- the image `U` of `L` in `Λ/pΛ`
    let U : Submodule (ZMod p) (Fin d → ZMod p) :=
      { carrier := {c | ∃ x ∈ L, rd M.y x = c}
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
          exact ⟨x + x', L.add_mem hx hx', rd_add M.y (hI x hx) (hI x' hx')⟩
        zero_mem' := ⟨0, L.zero_mem, rd_zero M.y⟩
        smul_mem' := by
          rintro a _ ⟨x, hx, rfl⟩
          refine ⟨(((a.val : ℕ) : ℤ_[p])) • x, L.smul_mem _ hx, ?_⟩
          rw [rd_zsmul M.y _ (hI x hx), toZMod_natCast_val] }
    have hmemU : ∀ c, c ∈ U ↔ ∃ x ∈ L, rd M.y x = c := fun c => Iff.rfl
    -- `L = {x ∈ Λ | rd x ∈ U}`
    have hchar : ∀ x, Integ M.y x → (x ∈ L ↔ rd M.y x ∈ U) := by
      intro x hx
      refine ⟨fun h => (hmemU _).2 ⟨x, h, rfl⟩, fun h => ?_⟩
      obtain ⟨x', hx', e⟩ := (hmemU _).1 h
      have hsub : x - x' ∈ L := h₁ ((rd_eq_iff M.y hx (hI x' hx')).1 e.symm)
      have := L.add_mem hsub hx'
      rwa [sub_add_cancel] at this
    have hUinv : ∀ gb ∈ (affK M.istar : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),
        ∀ u ∈ U, gb u ∈ U := by
      intro gb hgb u hu
      obtain ⟨γ, hγ, hγgb⟩ := himg hgb
      obtain ⟨x, hx, rfl⟩ := (hmemU _).1 hu
      exact (hmemU _).2 ⟨γ x, hL γ hγ x hx, hγgb x (hI x hx)⟩
    rcases affK_invariant M.istar U hUinv with hU | hU | hU
    · left
      refine le_antisymm (fun x hx => ?_) h₁
      have hxU : rd M.y x ∈ U := (hchar x (hI x hx)).1 hx
      rw [hU, Submodule.mem_bot] at hxU
      exact (rd_eq_zero_iff M.y (hI x hx)).1 hxU
    · right; left
      refine le_antisymm (fun x hx => ?_) (sup_le (fun w hw => ?_) h₁)
      · have hxI : Integ M.y x := hI x hx
        have hxU : rd M.y x ∈ U := (hchar x hxI).1 hx
        rw [hU, mem_wbar_iff, rd_apply] at hxU
        have hn : ‖M.y.repr x M.istar‖ ≤ ‖(p : ℚ_[p])‖ := (red_eq_zero_iff' (hxI M.istar)).1 hxU
        rw [Submodule.mem_sup]
        refine ⟨x - M.y.repr x M.istar • M.y M.istar, ⟨fun j => ?_, ?_⟩,
          M.y.repr x M.istar • M.y M.istar, fun j => ?_, sub_add_cancel _ _⟩
        · rw [repr_sub, repr_smul, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hj : M.istar = j
          · subst hj
            rw [if_pos rfl, mul_one, sub_self, norm_zero]
            exact zero_le_one
          · rw [if_neg hj, mul_zero, sub_zero]
            exact hxI j
        · rw [repr_sub, repr_smul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, sub_self]
        · rw [repr_smul, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hj : M.istar = j
          · rw [if_pos hj, mul_one]
            exact hn
          · rw [if_neg hj, mul_zero, norm_zero]
            exact norm_nonneg _
      · obtain ⟨hwI, hw0⟩ := hw
        rw [hchar w hwI, hU, mem_wbar_iff, rd_apply, hw0, red_zero]
    · right; right
      refine le_antisymm h₂ (fun x hx => ?_)
      rw [hchar x hx, hU]
      exact Submodule.mem_top
  · rintro (rfl | rfl | rfl)
    · intro γ hγ x hx
      exact preserves_p M.y γ (M.hΓ1 γ hγ) hx
    · intro γ hγ x hx
      rw [Submodule.mem_sup] at hx ⊢
      obtain ⟨w, hw, q, hq, rfl⟩ := hx
      refine ⟨γ w, ?_, γ q, preserves_p M.y γ (M.hΓ1 γ hγ) hq, (map_add γ w q).symm⟩
      rw [M.mem_lattW_iff] at hw ⊢
      exact ⟨M.hΓ1 γ hγ w hw.1, by rw [M.hΓ2 γ hγ w, hw.2]⟩
    · intro γ hγ x hx
      exact M.hΓ1 γ hγ x hx

end ModPModel

end LogShellEdge
