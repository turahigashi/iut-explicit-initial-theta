import LogShellEdge.ModPModel
import LogShellEdge.Unions

/-!
# The image of `Γ_K` modulo `p` in odd degree (Theorem 6.19, Corollary 6.23)

`OddModP p V g` is `ModPModel` for `d = 2g + 1`, `y_* = y 0` (`= y₁` of the note), with the three kinds of
elements used in the proof of Theorem 6.19:

* `kondoT`: Kondo's `Sp_{2g}(ℤ_p) ⊆ Γ_K` acting on `W = ⟨y₂, …, y_d⟩` and fixing `y₁` [Kondo26, Lemma 3.3],
  in the form of its symplectic transvections (as `OddKondo.kondoT`);
* `diag`: the maps `h_{λ,μ}` of step (2) on the first pair `(ȳ₂, ȳ₃)` (Proposition 6.17 with
  Lemma 6.18; `diag_of_level` derives them from `OddLevel`);
* `trans`: the translation `ȳ₁ ↦ ȳ₁ + ȳ₂` of step (4) (Theorem 6.5 or 6.14; `trans_of_level`).

`thm619`: the image of `Γ` in `GL(Λ/pΛ)` is `A_K`. `cor623`: the stable lattices between `pΛ` and `Λ`.
`thm619_of_inputs` assembles Theorem 6.19 from `OddLevel`, the trace data, Kondo's transvections and
Lemma 6.18 (as a hypothesis on `R_s`; proved for finite group rings in `FiniteGroupRing.exists_unit`).
-/

set_option autoImplicit false

noncomputable section

namespace LogShellEdge

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- `c ↦ c` with the coordinates `i`, `j` multiplied by `a`, `b`. -/
def scaleAt {d : ℕ} (i j : Fin d) (a b : ZMod p) (c : Fin d → ZMod p) : Fin d → ZMod p :=
  fun l => if l = i then a * c l else if l = j then b * c l else c l

/-- The data of §6.6 in odd degree `d = 2g + 1`. -/
structure OddModP (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] (g : ℕ) extends ModPModel p V (2 * g + 1) where
  hp : p ≠ 2
  hg : 0 < g
  histar : istar = 0
  /-- [Kondo26, Lemma 3.3]: the symplectic transvections of `W`, fixing `y₁` -/
  kondoT : ∀ v : V, y.repr v 0 = 0 → (∀ i, ‖y.repr v i‖ ≤ 1) →
    ∀ a : ℤ_[p], ∃ γ ∈ Γ, ∀ x, γ x = x + ((a : ℚ_[p]) * oddForm y x v) • v
  /-- Theorem 6.19, step (2) (Proposition 6.17 and Lemma 6.18): `h_{λ,μ}` on `(ȳ₂, ȳ₃)` -/
  diag : ∀ lam mu : ZMod p, lam ≠ 0 → mu ≠ 0 → ∃ φ ∈ Γ, ∀ x, Integ y x →
    rd y (φ x) = scaleAt (uIdx (⟨0, hg⟩ : Fin g)) (vIdx (⟨0, hg⟩ : Fin g)) lam mu⁻¹ (rd y x)
  /-- Theorem 6.19, step (4) (Theorem 6.5 or 6.14): `ȳ₁ ↦ ȳ₁ + ȳ₂` -/
  trans : ∃ φ ∈ Γ, ∀ x, Integ y x →
    rd y (φ x) = rd y x + rd y x 0 • Pi.single (uIdx (⟨0, hg⟩ : Fin g)) 1

/-! ## The splitting `Λ/pΛ = 𝔽_p ȳ₁ ⊕ W/pW` -/

/-- `c ↦ (c 0, (c (i + 1))ᵢ)`: `Λ/pΛ ≅ 𝔽_p × W/pW` (odd degree). -/
def splitO (g : ℕ) : (Fin (2 * g + 1) → ZMod p) ≃ₗ[ZMod p] ZMod p × (Fin (2 * g) → ZMod p) where
  toFun c := (c 0, blkO c)
  invFun x := fun i => if h : i.val = 0 then x.1 else x.2 ⟨i.val - 1, by omega⟩
  map_add' c c' := rfl
  map_smul' a c := rfl
  left_inv c := by
    funext i
    by_cases h : i.val = 0
    · simp only [h, dif_pos]
      exact congrArg c (Fin.ext h.symm)
    · simp only [h, dif_neg, not_false_eq_true, blkO]
      exact congrArg c (Fin.ext (by simp; omega))
  right_inv x := by
    ext j
    · simp
    · simp only [blkO]
      rw [dif_neg (by simp)]
      exact congrArg x.2 (Fin.ext (by simp))

theorem splitO_apply (g : ℕ) (c : Fin (2 * g + 1) → ZMod p) :
    splitO g c = (c 0, blkO c) := rfl

@[simp] theorem splitO_symm_split (g : ℕ) (c : Fin (2 * g + 1) → ZMod p) :
    (splitO g).symm (c 0, blkO c) = c := (splitO g).symm_apply_apply c

/-- Conjugation by `splitO`: from automorphisms of `𝔽_p × W/pW` to automorphisms of `Λ/pΛ`. -/
def conjO (g : ℕ) : ((ZMod p × (Fin (2 * g) → ZMod p)) ≃ₗ[ZMod p] (ZMod p × (Fin (2 * g) → ZMod p))) →*
    ((Fin (2 * g + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * g + 1) → ZMod p)) where
  toFun h := (splitO g).trans (h.trans (splitO g).symm)
  map_one' := by
    ext c i
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_one, id_eq, LinearEquiv.symm_apply_apply]
  map_mul' h₁ h₂ := by
    ext c i
    simp only [LinearEquiv.trans_apply, LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]

theorem conjO_apply (g : ℕ) (h : (ZMod p × (Fin (2 * g) → ZMod p)) ≃ₗ[ZMod p] (ZMod p × (Fin (2 * g) → ZMod p)))
    (c : Fin (2 * g + 1) → ZMod p) : conjO g h c = (splitO g).symm (h (c 0, blkO c)) := rfl

/-- `conjO g h = gb` as soon as `splitO (gb c) = h (splitO c)` for all `c`. -/
theorem conjO_eq_of (g : ℕ) (h : (ZMod p × (Fin (2 * g) → ZMod p)) ≃ₗ[ZMod p] (ZMod p × (Fin (2 * g) → ZMod p)))
    (G : (Fin (2 * g + 1) → ZMod p) → (Fin (2 * g + 1) → ZMod p))
    (hG : ∀ c, G c 0 = (h (c 0, blkO c)).1 ∧ blkO (G c) = (h (c 0, blkO c)).2) (c : Fin (2 * g + 1) → ZMod p) :
    conjO g h c = G c := by
  rw [conjO_apply]
  apply (splitO g).injective
  rw [LinearEquiv.apply_symm_apply, splitO_apply, (hG c).1, (hG c).2]

/-- `A ↦ extL A` as a monoid hom. -/
def extHom (W : Type*) [AddCommGroup W] [Module (ZMod p) W] :
    (W ≃ₗ[ZMod p] W) →* ((ZMod p × W) ≃ₗ[ZMod p] (ZMod p × W)) where
  toFun A := GenGL.extL A
  map_one' := by ext x <;> rfl
  map_mul' A B := by ext x <;> rfl

@[simp] theorem extHom_apply (W : Type*) [AddCommGroup W] [Module (ZMod p) W] (A : W ≃ₗ[ZMod p] W) :
    extHom (p := p) W A = GenGL.extL A := rfl

namespace OddModP

variable {g : ℕ} (M : OddModP p V g)

/-- The transvections of `W/pW` (from Kondo's), extended by the identity on `ȳ₁`, are in the image. -/
theorem transv_mem (v : Fin (2 * g) → ZMod p) (a : ZMod p) :
    conjO g (GenGL.extL (Symp.Gen.transvEquiv Symp.omegaForm_isAlt v a)) ∈ M.image := by
  set w := liftV M.y (unblkO v) with hw
  have hw0 : M.y.repr w 0 = 0 := repr_liftV_eq_zero M.y (by simp [unblkO])
  have hwI : Integ M.y w := integ_liftV M.y _
  obtain ⟨γ, hγ, hγx⟩ := M.kondoT w hw0 hwI ((a.val : ℕ) : ℤ_[p])
  refine ⟨γ, hγ, fun x hx => ?_⟩
  have ha : ‖((((a.val : ℕ) : ℤ_[p])) : ℚ_[p])‖ ≤ 1 := (((a.val : ℕ) : ℤ_[p])).2
  have hc : ‖((((a.val : ℕ) : ℤ_[p])) : ℚ_[p]) * oddForm M.y x w‖ ≤ 1 :=
    norm_mul_le_one ha (norm_oddForm_le M.y hx hwI)
  have hrd : rd M.y (γ x) = rd M.y x + (a * Symp.omega (blkO (rd M.y x)) v) • unblkO v := by
    rw [hγx x, rd_add M.y hx (integ_smul M.y hc hwI), rd_smul M.y hc hwI, rd_liftV,
      red_mul ha (norm_oddForm_le M.y hx hwI), red_coe, toZMod_natCast_val,
      red_oddForm M.y hx hwI, rd_liftV, blkO_unblkO]
  rw [hrd]
  refine (conjO_eq_of g _ (fun c => c + (a * Symp.omega (blkO c) v) • unblkO v)
    (fun c => ⟨?_, ?_⟩) (rd M.y x)).symm
  · simp [GenGL.extL, unblkO]
  · simp only [GenGL.extL, LinearEquiv.prodCongr_apply, Symp.Gen.transvEquiv_apply,
      Symp.Gen.transv_apply, Symp.omegaForm_apply, blkO_add, blkO_smul, blkO_unblkO]

/-- The pair `(u₀, v₀) = (e_{2·0}, -e_{2·0+1})` of the block, with `ω(u₀, v₀) = 1`. -/
theorem omega_u0_v0 (hg : 0 < g) :
    (Symp.omegaForm : LinearMap.BilinForm (ZMod p) (Fin (2 * g) → ZMod p))
      (Pi.single (Symp.ev (⟨0, hg⟩ : Fin g)) 1) (-Pi.single (Symp.od (⟨0, hg⟩ : Fin g)) 1) = 1 := by
  rw [map_neg, Symp.omegaForm_apply, Symp.omega_ev_od, neg_neg]

/-- `ω(x, v₀) = x(e_{2·0})` for `v₀ = -e_{2·0+1}`. -/
theorem flip_v0_apply (hg : 0 < g) (w : Fin (2 * g) → ZMod p) :
    ((Symp.omegaForm : LinearMap.BilinForm (ZMod p) (Fin (2 * g) → ZMod p)).flip
      (-Pi.single (Symp.od (⟨0, hg⟩ : Fin g)) 1)) w = w (Symp.ev (⟨0, hg⟩ : Fin g)) := by
  rw [LinearMap.BilinForm.flip_apply, map_neg, Symp.omegaForm_apply, Symp.omega_single_od, neg_neg]

/-- The dilations `h_{λ,1}` of `ȳ₂` (block index `0`) are in the image. -/
theorem dil_mem (lam : ZMod p) (hlam : lam ≠ 0) :
    conjO g (GenGL.extL (GenGL.dilF ((Symp.omegaForm : LinearMap.BilinForm (ZMod p) (Fin (2 * g) → ZMod p)).flip
      (-Pi.single (Symp.od (⟨0, M.hg⟩ : Fin g)) 1)) (Pi.single (Symp.ev (⟨0, M.hg⟩ : Fin g)) 1)
      (by rw [LinearMap.BilinForm.flip_apply]; exact omega_u0_v0 (p := p) M.hg) lam hlam)) ∈ M.image := by
  obtain ⟨φ, hφ, hφx⟩ := M.diag lam 1 hlam one_ne_zero
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [hφx x hx, inv_one]
  refine (conjO_eq_of g _ (scaleAt (uIdx (⟨0, M.hg⟩ : Fin g)) (vIdx (⟨0, M.hg⟩ : Fin g)) lam 1)
    (fun c => ⟨?_, ?_⟩) (rd M.y x)).symm
  · have h1 : (0 : Fin (2 * g + 1)) ≠ uIdx (⟨0, M.hg⟩ : Fin g) := by
      intro h; have := congrArg Fin.val h; simp [uIdx] at this
    have h2 : (0 : Fin (2 * g + 1)) ≠ vIdx (⟨0, M.hg⟩ : Fin g) := by
      intro h; have := congrArg Fin.val h; simp [vIdx] at this
    simp [scaleAt, GenGL.extL, h1, h2]
  · funext j
    simp only [GenGL.extL, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, GenGL.dilF_apply,
      flip_v0_apply (p := p) M.hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, blkO, scaleAt]
    by_cases hj : j = Symp.ev (⟨0, M.hg⟩ : Fin g)
    · subst hj
      have e : (⟨(Symp.ev (⟨0, M.hg⟩ : Fin g)).val + 1, by omega⟩ : Fin (2 * g + 1)) =
          uIdx (⟨0, M.hg⟩ : Fin g) := Fin.ext (by simp [uIdx])
      rw [if_pos e, Pi.single_eq_same]
      ring
    · have e : ¬((⟨j.val + 1, by omega⟩ : Fin (2 * g + 1)) = uIdx (⟨0, M.hg⟩ : Fin g)) := by
        intro h
        apply hj
        apply Fin.ext
        have := congrArg Fin.val h
        simp [uIdx] at this
        simp [this]
      rw [if_neg e, Pi.single_eq_of_ne hj, mul_zero, add_zero]
      split_ifs <;> ring

/-- The translation `ȳ₁ ↦ ȳ₁ + ȳ₂` is in the image. -/
theorem trans_mem : conjO g (GenGL.transL (Pi.single (⟨0, by have := M.hg; omega⟩ : Fin (2 * g)) 1)) ∈
    M.image := by
  obtain ⟨φ, hφ, hφx⟩ := M.trans
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [hφx x hx]
  refine (conjO_eq_of g _ (fun c => c + c 0 • Pi.single (uIdx (⟨0, M.hg⟩ : Fin g)) 1)
    (fun c => ⟨?_, ?_⟩) (rd M.y x)).symm
  · have h1 : (0 : Fin (2 * g + 1)) ≠ uIdx (⟨0, M.hg⟩ : Fin g) := by
      intro h; have := congrArg Fin.val h; simp [uIdx] at this
    simp [GenGL.transL_apply, Pi.single_apply, h1]
  · rw [GenGL.transL_apply, blkO_add, blkO_smul, blkO_single _ (by simp [uIdx])]
    rfl

/-- Theorem 6.19: the image of `Γ_K` in `GL(Λ/pΛ)` is `A_K = (W/pW) ⋊ GL(W/pW)`. -/
theorem thm619 : M.image = affK 0 := by
  have hi : M.istar = 0 := M.histar
  refine le_antisymm ?_ ?_
  · have h := M.toModPModel.image_le_affK
    rwa [hi] at h
  -- step (3): `GL(W/pW)` (extended by the identity on `ȳ₁`) is in the image
  have hF : ∃ lam : ZMod p, lam ≠ 0 ∧ lam ≠ 1 := by
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun h => two_ne_zero_zmod M.hp ?_⟩
    linear_combination -h
  have hHA : (M.image.comap (conjO g)).comap (extHom (p := p) (Fin (2 * g) → ZMod p)) = ⊤ :=
    GenGL.eq_top_of_symplectic Symp.omegaForm Symp.omegaForm_isAlt Symp.omegaForm_nondegenerate _
      (fun v a => by rw [Subgroup.mem_comap, Subgroup.mem_comap, extHom_apply]; exact M.transv_mem v a)
      (Pi.single (Symp.ev (⟨0, M.hg⟩ : Fin g)) 1) (-Pi.single (Symp.od (⟨0, M.hg⟩ : Fin g)) 1)
      (omega_u0_v0 M.hg)
      (fun lam hlam => by
        rw [Subgroup.mem_comap, Subgroup.mem_comap, extHom_apply]; exact M.dil_mem lam hlam)
      hF
  have hext : ∀ A : (Fin (2 * g) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * g) → ZMod p),
      GenGL.extL A ∈ M.image.comap (conjO g) := by
    intro A
    have h : A ∈ (M.image.comap (conjO g)).comap (extHom (p := p) (Fin (2 * g) → ZMod p)) := by
      rw [hHA]; exact Subgroup.mem_top A
    rwa [Subgroup.mem_comap, extHom_apply] at h
  -- step (4): all of `A_K`
  have hne : (Pi.single (⟨0, by have := M.hg; omega⟩ : Fin (2 * g)) (1 : ZMod p) :
      Fin (2 * g) → ZMod p) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by have := M.hg; omega⟩
    simp at this
  have haff : GenGL.affGrp (F := ZMod p) (Fin (2 * g) → ZMod p) ≤ M.image.comap (conjO g) :=
    GenGL.affGrp_le _ hext _ hne (Subgroup.mem_comap.mpr M.trans_mem)
  intro gb hgb
  let gb' := (splitO g).symm.trans (gb.trans (splitO g))
  have hgb' : gb' ∈ GenGL.affGrp (F := ZMod p) (Fin (2 * g) → ZMod p) := by
    intro x
    have h1 : ((splitO g).symm x) 0 = x.1 := by
      have := congrArg Prod.fst ((splitO g).apply_symm_apply x)
      rwa [splitO_apply] at this
    show (splitO g (gb ((splitO g).symm x))).1 = x.1
    rw [splitO_apply]
    exact (hgb ((splitO g).symm x)).trans h1
  have h := haff hgb'
  have e : conjO g gb' = gb := by
    ext c i
    simp only [conjO_apply, gb', LinearEquiv.trans_apply, ← splitO_apply, LinearEquiv.symm_apply_apply]
  rw [← e]
  exact h

/-- Corollary 6.23 (odd degree): the lattices `pΛ ⊆ L ⊆ Λ` stable under `Γ_K` are `pΛ`, `W + pΛ`, `Λ`. -/
theorem cor623 (L : Submodule ℤ_[p] V) (h₁ : lattP M.y ≤ L) (h₂ : L ≤ lattL M.y) :
    (∀ γ ∈ M.Γ, ∀ x ∈ L, γ x ∈ L) ↔
      (L = lattP M.y ∨ L = lattW M.y 0 ⊔ lattP M.y ∨ L = lattL M.y) := by
  have h := M.stable_lattices (by rw [M.thm619, M.histar]) L h₁ h₂
  rwa [M.histar] at h

end OddModP

/-! ## From `OddLevel` -/

section FromLevel

variable {s : ℕ} {R : Type*} [Ring R] [Algebra (ZMod (p ^ s)) R]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {g : ℕ}

/-- The reduction `ℤ/p^s → 𝔽_p`. -/
abbrev castP (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s) : ZMod (p ^ s) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : s ≠ 0)) (ZMod p)

theorem norm_liftS_le {n : ℕ} (c : ZMod n) : ‖liftS p c‖ ≤ 1 := by
  unfold liftS
  exact_mod_cast (((c.val : ℕ) : ℤ_[p])).2

theorem red_liftS (hs : 1 ≤ s) (c : ZMod (p ^ s)) : red (liftS p c) = castP p hs c := by
  haveI : NeZero (p ^ s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [liftS, red_natCast, castP, ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A map that is diagonal modulo `p^sΛ` on the basis acts on `Λ/pΛ` by the reduced diagonal. -/
theorem rd_apply_diag {d : ℕ} (y : Module.Basis (Fin d) ℚ_[p] V) (φ : V ≃ₗ[ℚ_[p]] V) (hs : 1 ≤ s)
    (c : Fin d → ZMod (p ^ s)) (h : ∀ i, CongrPow y s (φ (y i)) (liftS p (c i) • y i)) (x : V)
    (hx : Integ y x) : rd y (φ x) = fun l => castP p hs (c l) * rd y x l := by
  rw [rd_apply_of_basis y φ hs (fun i => liftS p (c i) • y i)
    (fun i => integ_smul y (norm_liftS_le (c i)) (integ_basis y i)) h x hx]
  funext l
  simp only [rd_smul y (norm_liftS_le _) (integ_basis y _), rd_basis, red_liftS hs, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single l (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [mul_comm]

/-- Step (2) of the proof of Theorem 6.19 from Proposition 6.17 and Lemma 6.18 (`units`). -/
theorem diag_of_level (L : OddLevel p s R M₁ M₂ V g) (hg : 0 < g)
    (units : ∀ lam mu : ZMod p, lam ≠ 0 → mu ≠ 0 →
      ∃ a : Rˣ, castP p L.hs (L.ε a) = lam ∧ castP p L.hs (L.χ₀ a) = mu) :
    ∀ lam mu : ZMod p, lam ≠ 0 → mu ≠ 0 → ∃ φ ∈ L.Γ, ∀ x, Integ L.y x →
      rd L.y (φ x) = scaleAt (uIdx (⟨0, hg⟩ : Fin g)) (vIdx (⟨0, hg⟩ : Fin g)) lam mu⁻¹ (rd L.y x) := by
  intro lam mu hlam hmu
  obtain ⟨a, ha1, ha2⟩ := units lam mu hlam hmu
  obtain ⟨φ, hφ, h1, h2, h3⟩ := L.prop617 ⟨0, hg⟩ a
  set i₁ := uIdx (⟨0, hg⟩ : Fin g)
  set i₂ := vIdx (⟨0, hg⟩ : Fin g)
  have h12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂, uIdx, vIdx] at this
  let c : Fin (2 * g + 1) → ZMod (p ^ s) := fun l =>
    if l = i₁ then L.ε a else if l = i₂ then L.ε (L.dag ((a⁻¹ : Rˣ) : R)) else 1
  have hn : 2 ≤ p ^ s := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos L.hs
  have hc : ∀ l, CongrPow L.y s (φ (L.y l)) (liftS p (c l) • L.y l) := by
    intro l
    by_cases hl1 : l = i₁
    · subst hl1; simpa [c] using h1
    · by_cases hl2 : l = i₂
      · subst hl2; simpa [c, Ne.symm h12] using h2
      · simpa [c, hl1, hl2, liftS_one hn] using h3 l hl1 hl2
  have hinv : castP p L.hs (L.ε (L.dag ((a⁻¹ : Rˣ) : R))) = mu⁻¹ := by
    have h := GroupRing.eps_dag_inv_mul L.ε L.χ₀ L.dag L.hdag_eps a
    have h' := congrArg (castP p L.hs) h
    rw [map_mul, map_one, ha2] at h'
    exact eq_inv_of_mul_eq_one_left h'
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [rd_apply_diag L.y φ L.hs c hc x hx]
  funext l
  simp only [scaleAt, c]
  by_cases hl1 : l = i₁
  · simp [hl1, ha1]
  · by_cases hl2 : l = i₂
    · simp [hl2, Ne.symm h12, hinv]
    · simp [hl1, hl2, map_one]

/-- Step (4) of the proof of Theorem 6.19 from Theorem 6.14. -/
theorem trans_of_level (L : OddLevel p s R M₁ M₂ V g) (hg : 0 < g) (ρ₀ : R) (t : ZMod (p ^ s))
    (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t) :
    ∃ φ ∈ L.Γ, ∀ x, Integ L.y x →
      rd L.y (φ x) = rd L.y x + rd L.y x 0 • Pi.single (uIdx (⟨0, hg⟩ : Fin g)) 1 := by
  obtain ⟨φ, hφ, h0, hi⟩ := L.thm614 hg ρ₀ t u hu hε hχ
  set i₁ := uIdx (⟨0, hg⟩ : Fin g)
  refine ⟨φ, hφ, fun x hx => ?_⟩
  let v : Fin (2 * g + 1) → V := fun l => if l = 0 then L.y 0 + L.y i₁ else L.y l
  have hv : ∀ l, Integ L.y (v l) := by
    intro l
    by_cases hl : l = 0
    · simp only [v, hl, if_true]; exact integ_add L.y (integ_basis L.y _) (integ_basis L.y _)
    · simp only [v, hl, if_false]; exact integ_basis L.y _
  have hc : ∀ l, CongrPow L.y s (φ (L.y l)) (v l) := by
    intro l
    by_cases hl : l = 0
    · subst hl; simpa [v] using h0
    · simpa [v, hl] using hi l hl
  rw [rd_apply_of_basis L.y φ L.hs v hv hc x hx]
  funext l
  simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ (0 : Fin (2 * g + 1)))]
  simp only [if_true, rd_add L.y (integ_basis L.y _) (integ_basis L.y _), rd_basis, Pi.add_apply]
  have hrest : ∑ i ∈ Finset.univ \ {0}, rd L.y x i * rd L.y (if i = 0 then L.y 0 + L.y i₁ else L.y i) l =
      ∑ i ∈ Finset.univ \ {0}, rd L.y x i * (Pi.single i 1 : Fin (2 * g + 1) → ZMod p) l := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi0 : i ≠ 0 := by simpa using hi
    rw [if_neg hi0, rd_basis]
  rw [hrest]
  have hsum : ∀ (f : Fin (2 * g + 1) → ZMod p), ∑ i, f i * (Pi.single i 1 : Fin (2 * g + 1) → ZMod p) l = f l := by
    intro f
    rw [Finset.sum_eq_single l (fun i _ hi => by simp [Pi.single_apply, Ne.symm hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have htot := hsum (rd L.y x)
  rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ (0 : Fin (2 * g + 1)))] at htot
  rw [mul_add, ← htot]
  ring

/-- Theorem 6.19 from the inputs: `OddLevel` (with Theorem 6.12 inside `realize`), the trace data
(Lemma 3.4, [Kondo, Theorem 1.3]), Kondo's transvections [Kondo26, Lemma 3.3], an element `ρ₀` with
`α(ρ₀) ≢ 1 (mod p)` and Lemma 6.18 for `R_s`. -/
theorem thm619_of_inputs (L : OddLevel p s R M₁ M₂ V g) (hp : p ≠ 2) (hg : 0 < g)
    (τ : V →ₗ[ℚ_[p]] ℚ_[p]) (hΓ2 : ∀ γ ∈ L.Γ, ∀ x, τ (γ x) = τ x)
    (hker : ∀ i, i ≠ 0 → τ (L.y i) = 0) (hτ : τ (L.y 0) ≠ 0)
    (kondoT : ∀ v : V, L.y.repr v 0 = 0 → (∀ i, ‖L.y.repr v i‖ ≤ 1) →
      ∀ a : ℤ_[p], ∃ γ ∈ L.Γ, ∀ x, γ x = x + ((a : ℚ_[p]) * oddForm L.y x v) • v)
    (units : ∀ lam mu : ZMod p, lam ≠ 0 → mu ≠ 0 →
      ∃ a : Rˣ, castP p L.hs (L.ε a) = lam ∧ castP p L.hs (L.χ₀ a) = mu)
    (ρ₀ : R) (t : ZMod (p ^ s)) (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t)
    (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t)
    (gb : (Fin (2 * g + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * g + 1) → ZMod p)) :
    gb ∈ affK 0 ↔ ∃ γ ∈ L.Γ, ∀ x, Integ L.y x → rd L.y (γ x) = gb (rd L.y x) := by
  let M : OddModP p V g :=
    { Γ := L.Γ, y := L.y, τ := τ, istar := 0, hΓ1 := L.hΓ1, hΓ2 := hΓ2, hker := hker, hτ := hτ,
      hp := hp, hg := hg, histar := rfl, kondoT := kondoT, diag := diag_of_level L hg units,
      trans := trans_of_level L hg ρ₀ t u hu hε hχ }
  rw [← M.thm619]
  exact Iff.rfl

end FromLevel

end LogShellEdge
