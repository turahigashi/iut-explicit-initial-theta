import LogShellEdge.ModPOdd
import LogShellEdge.Realize

/-!
# The image of `Γ_K` modulo `p` in even degree `d ≥ 4` (Theorem 6.22, Corollary 6.23)

`EvenModP p V g` is `ModPModel` for `d = 2g` (`g ≥ 2`), `y_* = y 1` (`= y₂` of the note), with the elements
used in the proof of Theorem 6.22. In the note's numbering, `W/pW = ⟨ȳ₁⟩ ⊕ H` with
`H = ⟨ȳ₃, …, ȳ_d⟩` (here the indices `0` and `2, …, 2g - 1`):

* `kondoT`: Kondo's `Sp_{d-2}(ℤ_p)` on `⟨y₃, …, y_d⟩`, fixing `y₁`, `y₂` [Kondo26, Lemma 3.3], in the
  form of its symplectic transvections (as `CycloData.kondoT`);
* `diagH`: the dilations of `ȳ₃` fixing the other `ȳ_l` (Proposition 6.17 on the pair `(y₃, y₄)` with
  `μ = 1`, Lemma 6.18);
* `dil1`: the dilations of `ȳ₁` (Proposition 6.21(a));
* `shear`: `ȳ₁ ↦ ȳ₁ + ȳ₃` (Proposition 6.21(b));
* `hR`: Lemma 4.1, from which Proposition 4.4(a) gives `T_a` (`ȳ₂ ↦ ȳ₂ + ȳ₁`) and the `U_w`
  (`evenMoves_of_realizes`).

`thm622`: the image of `Γ` in `GL(Λ/pΛ)` is `A_K`. `cor623`: the stable lattices. `thm622_of_inputs`
assembles Theorem 6.22 from `EvenLevel` and the other inputs.
-/

set_option autoImplicit false

noncomputable section

namespace LogShellEdge

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- The data of §6.6 in even degree `d = 2g ≥ 4` with `μ_p ⊄ K`. -/
structure EvenModP (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] (g : ℕ) extends ModPModel p V (2 * g) where
  hp : p ≠ 2
  hg : 1 < g
  histar : istar = ⟨1, by omega⟩
  /-- [Kondo26, Lemma 3.3]: the symplectic transvections of `⟨y₃, …, y_d⟩`, fixing `y₁`, `y₂` -/
  kondoT : ∀ v : V, (∀ i : Fin (2 * g), i.val < 2 → y.repr v i = 0) → (∀ i, ‖y.repr v i‖ ≤ 1) →
    ∀ a : ℤ_[p], ∃ γ ∈ Γ, ∀ x, γ x = x + ((a : ℚ_[p]) * blockForm y x v) • v
  /-- Proposition 6.17 (pair `(y₃, y₄)`, `μ = 1`) and Lemma 6.18: the dilations of `ȳ₃` -/
  diagH : ∀ lam : ZMod p, lam ≠ 0 → ∃ φ ∈ Γ, ∀ x, Integ y x →
    rd y (φ x) = scaleAt ⟨2, by omega⟩ ⟨3, by omega⟩ lam 1 (rd y x)
  /-- Proposition 6.21(a): the dilations of `ȳ₁` -/
  dil1 : ∀ lam : ZMod p, lam ≠ 0 → ∃ φ ∈ Γ, ∀ x, Integ y x →
    rd y (φ x) = scaleAt ⟨0, by omega⟩ ⟨1, by omega⟩ lam 1 (rd y x)
  /-- Proposition 6.21(b): `ȳ₁ ↦ ȳ₁ + ȳ₃` -/
  shear : ∃ φ ∈ Γ, ∀ x, Integ y x →
    rd y (φ x) = rd y x + rd y x ⟨0, by omega⟩ • Pi.single (⟨2, by omega⟩ : Fin (2 * g)) 1
  /-- Lemma 4.1 (realization of free-group automorphisms), for Proposition 4.4(a) -/
  hR : RealizesEven Γ y (by omega)

/-! ## The splitting `Λ/pΛ = 𝔽_p ȳ₂ ⊕ (𝔽_p ȳ₁ ⊕ H)` -/

/-- `c ↦ (c 1, (c 0, c 2, …, c (2g-1)))`: `Λ/pΛ ≅ 𝔽_p × W/pW` (even degree; in `W/pW` the index `0` is `ȳ₁`
and the index `j + 1` is the block index `j`, i.e. `ȳ_{j+3}`). -/
def splitE (g : ℕ) (hg : 1 < g) :
    (Fin (2 * g) → ZMod p) ≃ₗ[ZMod p] ZMod p × (Fin (2 * (g - 1) + 1) → ZMod p) where
  toFun c := (c ⟨1, by omega⟩, Fin.cons (c ⟨0, by omega⟩) (blkC c))
  invFun x := fun i => if h1 : i.val = 1 then x.1 else if h0 : i.val = 0 then x.2 0
    else x.2 ⟨i.val - 1, by omega⟩
  map_add' c c' := by
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [blkC_add]
  map_smul' a c := by
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [blkC_smul]
  left_inv c := by
    funext i
    by_cases h1 : i.val = 1
    · simp only [h1, dif_pos]
      exact congrArg c (Fin.ext h1.symm)
    · by_cases h0 : i.val = 0
      · simp only [h1, h0, dif_neg, dif_pos, not_false_eq_true, Fin.cons_zero]
        exact congrArg c (Fin.ext h0.symm)
      · simp only [h1, h0, dif_neg, not_false_eq_true]
        have e : (⟨i.val - 1, by omega⟩ : Fin (2 * (g - 1) + 1)) = Fin.succ ⟨i.val - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e, Fin.cons_succ]
        simp only [blkC]
        exact congrArg c (Fin.ext (by simp; omega))
  right_inv x := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [Fin.cons_succ, blkC]
      rw [dif_neg (by simp), dif_neg (by simp)]
      exact congrArg x.2 (Fin.ext (by simp))

theorem splitE_apply (g : ℕ) (hg : 1 < g) (c : Fin (2 * g) → ZMod p) :
    splitE g hg c = (c ⟨1, by omega⟩, Fin.cons (c ⟨0, by omega⟩) (blkC c)) := rfl

/-- Conjugation by `splitE`. -/
def conjE (g : ℕ) (hg : 1 < g) :
    ((ZMod p × (Fin (2 * (g - 1) + 1) → ZMod p)) ≃ₗ[ZMod p] (ZMod p × (Fin (2 * (g - 1) + 1) → ZMod p))) →*
      ((Fin (2 * g) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * g) → ZMod p)) where
  toFun h := (splitE g hg).trans (h.trans (splitE g hg).symm)
  map_one' := by
    ext c i
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_one, id_eq, LinearEquiv.symm_apply_apply]
  map_mul' h₁ h₂ := by
    ext c i
    simp only [LinearEquiv.trans_apply, LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]

/-- `conjE h = G` as soon as `splitE (G c) = h (splitE c)` for all `c`. -/
theorem conjE_eq_of (g : ℕ) (hg : 1 < g)
    (h : (ZMod p × (Fin (2 * (g - 1) + 1) → ZMod p)) ≃ₗ[ZMod p] (ZMod p × (Fin (2 * (g - 1) + 1) → ZMod p)))
    (G : (Fin (2 * g) → ZMod p) → (Fin (2 * g) → ZMod p))
    (hG : ∀ c, splitE g hg (G c) = h (splitE g hg c)) (c : Fin (2 * g) → ZMod p) :
    conjE g hg h c = G c := by
  show (splitE g hg).symm (h (splitE g hg c)) = G c
  rw [← hG c, LinearEquiv.symm_apply_apply]

/-- `A ↦ (w ↦ (w 0, A (w 1, …)))`: `GL(H) → GL(𝔽_p ȳ₁ ⊕ H)`. -/
def extHE (m : ℕ) : ((Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p)) →*
    ((Fin (m + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (m + 1) → ZMod p)) where
  toFun A := (Fin.consLinearEquiv (ZMod p) (fun _ : Fin (m + 1) => ZMod p)).symm.trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl (ZMod p) (ZMod p)) A).trans
      (Fin.consLinearEquiv (ZMod p) (fun _ : Fin (m + 1) => ZMod p)))
  map_one' := by ext w i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
  map_mul' A B := by ext w i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]

theorem extHE_apply (m : ℕ) (A : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p))
    (w : Fin (m + 1) → ZMod p) : extHE m A w = Fin.cons (w 0) (A (Fin.tail w)) := by
  ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [extHE]

theorem fin_cons_add_smul_single {m : ℕ} (a t : ZMod p) (u : Fin m → ZMod p) (k : Fin m) :
    (Fin.cons a (u + t • Pi.single k 1) : Fin (m + 1) → ZMod p) =
      Fin.cons a u + t • Pi.single k.succ 1 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.succ_inj]

theorem red_intCast (n : ℤ) : red ((n : ℤ) : ℚ_[p]) = (n : ZMod p) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using red_natCast (p := p) k
  · rw [Int.cast_neg, red_neg, Int.cast_neg]
    simpa using congrArg Neg.neg (red_natCast (p := p) k)

section ConsHelpers

variable {m : ℕ}

theorem extHE_cons (A : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p)) (t : ZMod p) (u : Fin m → ZMod p) :
    extHE m A (Fin.cons t u) = Fin.cons t (A u) := by
  rw [extHE_apply, Fin.cons_zero, Fin.tail_cons]

theorem extHE_inv_cons (A : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p)) (t : ZMod p) (u : Fin m → ZMod p) :
    ((extHE m A)⁻¹ : (Fin (m + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (m + 1) → ZMod p)) (Fin.cons t u) =
      Fin.cons t (A.symm u) := by
  apply (extHE m A).injective
  rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq, extHE_cons,
    LinearEquiv.apply_symm_apply]

theorem basisFun_coord_cons_zero (t : ZMod p) (u : Fin m → ZMod p) :
    (Pi.basisFun (ZMod p) (Fin (m + 1))).coord 0 (Fin.cons t u) = t := by
  simp

theorem basisFun_coord_cons_succ (k : Fin m) (t : ZMod p) (u : Fin m → ZMod p) :
    (Pi.basisFun (ZMod p) (Fin (m + 1))).coord k.succ (Fin.cons t u) = u k := by
  simp

theorem cons_add_smul_zero (t a : ZMod p) (u : Fin m → ZMod p) :
    (Fin.cons t u : Fin (m + 1) → ZMod p) + a • Pi.single 0 1 = Fin.cons (t + a) u := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Pi.single_apply, Fin.succ_ne_zero]

end ConsHelpers

section AffHelpers

variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

theorem extL_apply' (A : W ≃ₗ[ZMod p] W) (x : ZMod p × W) : GenGL.extL A x = (x.1, A x.2) := rfl

theorem extL_inv_apply (A : W ≃ₗ[ZMod p] W) (x : ZMod p × W) :
    ((GenGL.extL A)⁻¹ : (ZMod p × W) ≃ₗ[ZMod p] (ZMod p × W)) x = (x.1, A.symm x.2) := by
  apply (GenGL.extL A).injective
  rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq, extL_apply']
  simp

theorem extL_conj_transL (A : W ≃ₗ[ZMod p] W) (u : W) :
    GenGL.extL A * GenGL.transL u * (GenGL.extL A)⁻¹ = GenGL.transL (A u) := by
  ext x
  · simp only [LinearEquiv.mul_apply, extL_inv_apply, GenGL.transL_apply, extL_apply']
  · simp only [LinearEquiv.mul_apply, extL_inv_apply, GenGL.transL_apply, extL_apply', map_add,
      map_smul, LinearEquiv.apply_symm_apply]

theorem transL_mul_transL (u v : W) :
    GenGL.transL (F := ZMod p) u * GenGL.transL v = GenGL.transL (u + v) := by
  ext x
  · simp [GenGL.transL_apply]
  · simp only [LinearEquiv.mul_apply, GenGL.transL_apply, smul_add]
    abel

theorem transL_inv (u : W) : (GenGL.transL (F := ZMod p) u)⁻¹ = GenGL.transL (-u) := by
  rw [inv_eq_iff_mul_eq_one, transL_mul_transL, add_neg_cancel]
  ext x <;> simp [GenGL.transL_apply]

end AffHelpers

namespace EvenModP

variable {g : ℕ} (M : EvenModP p V g)

/-- Kondo's transvections of the block `H`, extended to `W/pW` and to `Λ/pΛ`, are in the image. -/
theorem transvH_mem (v : Fin (2 * (g - 1)) → ZMod p) (a : ZMod p) :
    conjE g M.hg (GenGL.extL (extHE (2 * (g - 1)) (Symp.Gen.transvEquiv Symp.omegaForm_isAlt v a))) ∈
      M.image := by
  set w := liftV M.y (unblkC v) with hw
  have hw0 : ∀ i : Fin (2 * g), i.val < 2 → M.y.repr w i = 0 := fun i hi =>
    repr_liftV_eq_zero M.y (by simp only [unblkC]; rw [dif_neg (by omega)])
  have hwI : Integ M.y w := integ_liftV M.y _
  obtain ⟨γ, hγ, hγx⟩ := M.kondoT w hw0 hwI ((a.val : ℕ) : ℤ_[p])
  refine ⟨γ, hγ, fun x hx => ?_⟩
  have ha : ‖((((a.val : ℕ) : ℤ_[p])) : ℚ_[p])‖ ≤ 1 := (((a.val : ℕ) : ℤ_[p])).2
  have hc : ‖((((a.val : ℕ) : ℤ_[p])) : ℚ_[p]) * blockForm M.y x w‖ ≤ 1 :=
    norm_mul_le_one ha (norm_blockForm_le M.y hx hwI)
  have hrd : rd M.y (γ x) = rd M.y x + (a * Symp.omega (blkC (rd M.y x)) v) • unblkC v := by
    rw [hγx x, rd_add M.y hx (integ_smul M.y hc hwI), rd_smul M.y hc hwI, rd_liftV,
      red_mul ha (norm_blockForm_le M.y hx hwI), red_coe, toZMod_natCast_val,
      red_blockForm M.y hx hwI, rd_liftV, blkC_unblkC]
  rw [hrd]
  refine (conjE_eq_of g M.hg _ (fun c => c + (a * Symp.omega (blkC c) v) • unblkC v)
    (fun c => ?_) (rd M.y x)).symm
  have u0 : unblkC v ⟨0, by have := M.hg; omega⟩ = 0 := by simp [unblkC]
  have u1 : unblkC v ⟨1, by have := M.hg; omega⟩ = 0 := by simp [unblkC]
  rw [splitE_apply, splitE_apply]
  simp only [GenGL.extL, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, extHE_apply,
    Fin.cons_zero, Fin.tail_cons, Symp.Gen.transvEquiv_apply, Symp.Gen.transv_apply,
    Symp.omegaForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0, u1, mul_zero, add_zero,
    blkC_add, blkC_smul, blkC_unblkC]

/-- The pair `(e_{2·0}, -e_{2·0+1})` of the block `H`, with `ω = 1`. -/
theorem omegaH_u0_v0 (hg : 1 < g) :
    (Symp.omegaForm : LinearMap.BilinForm (ZMod p) (Fin (2 * (g - 1)) → ZMod p))
      (Pi.single (Symp.ev (⟨0, by omega⟩ : Fin (g - 1))) 1)
      (-Pi.single (Symp.od (⟨0, by omega⟩ : Fin (g - 1))) 1) = 1 := by
  rw [map_neg, Symp.omegaForm_apply, Symp.omega_ev_od, neg_neg]

theorem flipH_v0_apply (hg : 1 < g) (w : Fin (2 * (g - 1)) → ZMod p) :
    ((Symp.omegaForm : LinearMap.BilinForm (ZMod p) (Fin (2 * (g - 1)) → ZMod p)).flip
      (-Pi.single (Symp.od (⟨0, by omega⟩ : Fin (g - 1))) 1)) w =
        w (Symp.ev (⟨0, by omega⟩ : Fin (g - 1))) := by
  rw [LinearMap.BilinForm.flip_apply, map_neg, Symp.omegaForm_apply, Symp.omega_single_od, neg_neg]

/-- The dilations of `ȳ₃` (block index `0`) are in the image (Proposition 6.17). -/
theorem dilH_mem (lam : ZMod p) (hlam : lam ≠ 0) :
    conjE g M.hg (GenGL.extL (extHE (2 * (g - 1)) (GenGL.dilF
      ((Symp.omegaForm : LinearMap.BilinForm (ZMod p) (Fin (2 * (g - 1)) → ZMod p)).flip
        (-Pi.single (Symp.od (⟨0, by have := M.hg; omega⟩ : Fin (g - 1))) 1))
      (Pi.single (Symp.ev (⟨0, by have := M.hg; omega⟩ : Fin (g - 1))) 1)
      (by rw [LinearMap.BilinForm.flip_apply]; exact omegaH_u0_v0 (p := p) M.hg) lam hlam))) ∈
      M.image := by
  obtain ⟨φ, hφ, hφx⟩ := M.diagH lam hlam
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [hφx x hx]
  refine (conjE_eq_of g M.hg _ (scaleAt ⟨2, by have := M.hg; omega⟩ ⟨3, by have := M.hg; omega⟩ lam 1)
    (fun c => ?_) (rd M.y x)).symm
  rw [splitE_apply, splitE_apply]
  simp only [GenGL.extL, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, extHE_apply,
    Fin.cons_zero, Fin.tail_cons]
  have h01 : ∀ i : Fin (2 * g), i.val < 2 → scaleAt ⟨2, by have := M.hg; omega⟩
      ⟨3, by have := M.hg; omega⟩ lam 1 c i = c i := by
    intro i hi
    have h2 : i ≠ ⟨2, by have := M.hg; omega⟩ := by intro h; rw [h] at hi; simp at hi
    have h3 : i ≠ ⟨3, by have := M.hg; omega⟩ := by intro h; rw [h] at hi; simp at hi
    simp [scaleAt, h2, h3]
  rw [h01 _ (by simp), h01 _ (by simp)]
  congr 2
  funext j
  rw [GenGL.dilF_apply, flipH_v0_apply (p := p) M.hg]
  simp only [blkC, scaleAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = Symp.ev (⟨0, by have := M.hg; omega⟩ : Fin (g - 1))
  · subst hj
    have e : (⟨(Symp.ev (⟨0, by have := M.hg; omega⟩ : Fin (g - 1))).val + 2, by omega⟩ : Fin (2 * g)) =
        ⟨2, by have := M.hg; omega⟩ := Fin.ext (by simp)
    rw [if_pos e, Pi.single_eq_same]
    ring
  · have e : ¬((⟨j.val + 2, by omega⟩ : Fin (2 * g)) = ⟨2, by have := M.hg; omega⟩) := by
      intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simp at this; simp [this]
    rw [if_neg e, Pi.single_eq_of_ne hj, mul_zero, add_zero]
    split_ifs <;> ring

/-- The dilations of `ȳ₁` (index `0` of `W/pW`) are in the image (Proposition 6.21(a)). -/
theorem dil0_mem (lam : ZMod p) (hlam : lam ≠ 0) :
    conjE g M.hg (GenGL.extL (GenGL.dilF (LinearMap.proj 0 : (Fin (2 * (g - 1) + 1) → ZMod p) →ₗ[ZMod p] ZMod p)
      (Pi.single 0 1) (by simp) lam hlam)) ∈ M.image := by
  obtain ⟨φ, hφ, hφx⟩ := M.dil1 lam hlam
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [hφx x hx]
  refine (conjE_eq_of g M.hg _ (scaleAt ⟨0, by have := M.hg; omega⟩ ⟨1, by have := M.hg; omega⟩ lam 1)
    (fun c => ?_) (rd M.y x)).symm
  rw [splitE_apply, splitE_apply]
  have h10 : (⟨1, by have := M.hg; omega⟩ : Fin (2 * g)) ≠ ⟨0, by have := M.hg; omega⟩ := by simp
  simp only [GenGL.extL, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, GenGL.dilF_apply,
    LinearMap.proj_apply, Fin.cons_zero]
  refine Prod.ext ?_ ?_
  · simp [scaleAt, h10]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [scaleAt]; ring
    · have hne : (⟨i.val + 2, by omega⟩ : Fin (2 * g)) ≠ ⟨0, by have := M.hg; omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hne' : (⟨i.val + 2, by omega⟩ : Fin (2 * g)) ≠ ⟨1, by have := M.hg; omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [scaleAt, blkC, hne, hne', Fin.succ_ne_zero]

/-- `ȳ₁ ↦ ȳ₁ + ȳ₃` is in the image (Proposition 6.21(b)). -/
theorem shear_mem :
    conjE g M.hg (GenGL.extL (GenGL.transvF
      (LinearMap.proj 0 : (Fin (2 * (g - 1) + 1) → ZMod p) →ₗ[ZMod p] ZMod p)
      (Pi.single (⟨0, by have := M.hg; omega⟩ : Fin (2 * (g - 1))).succ 1) (by simp))) ∈ M.image := by
  obtain ⟨φ, hφ, hφx⟩ := M.shear
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [hφx x hx]
  refine (conjE_eq_of g M.hg _ (fun c => c + c ⟨0, by have := M.hg; omega⟩ •
      Pi.single (⟨2, by have := M.hg; omega⟩ : Fin (2 * g)) 1) (fun c => ?_) (rd M.y x)).symm
  rw [splitE_apply, splitE_apply]
  simp only [GenGL.extL, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, GenGL.transvF_apply,
    LinearMap.proj_apply, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, blkC_add, blkC_smul,
    blkC_single _ (by simp : 2 ≤ (⟨2, by have := M.hg; omega⟩ : Fin (2 * g)).val)]
  have h1 : (Pi.single (⟨2, by have := M.hg; omega⟩ : Fin (2 * g)) (1 : ZMod p) : Fin (2 * g) → ZMod p)
      ⟨1, by have := M.hg; omega⟩ = 0 := by
    simp [Pi.single_apply]
  have h0 : (Pi.single (⟨2, by have := M.hg; omega⟩ : Fin (2 * g)) (1 : ZMod p) : Fin (2 * g) → ZMod p)
      ⟨0, by have := M.hg; omega⟩ = 0 := by
    simp [Pi.single_apply]
  rw [h1, h0, mul_zero, add_zero, add_zero]
  congr 1
  exact fin_cons_add_smul_single _ _ _ _

/-- `T_a` (Proposition 4.4(a)) modulo `p`: `ȳ₂ ↦ ȳ₂ + ȳ₁`, i.e. the translation by `ȳ₁`. -/
theorem ta_mem :
    conjE g M.hg (GenGL.transL (Pi.single 0 1 : Fin (2 * (g - 1) + 1) → ZMod p)) ∈ M.image := by
  obtain ⟨⟨γ, hγ, hγy⟩, -⟩ := evenMoves_of_realizes (by have := M.hg; omega) M.Γ M.y M.hR
  refine ⟨γ, hγ, fun x hx => ?_⟩
  have hγx : γ x = x + M.y.repr x ⟨1, by have := M.hg; omega⟩ • M.y ⟨0, by have := M.hg; omega⟩ :=
    apply_of_move M.y (γ : V →ₗ[ℚ_[p]] V) _ _ hγy x
  rw [hγx, rd_add M.y hx (integ_smul M.y (hx _) (integ_basis M.y _)), rd_smul M.y (hx _) (integ_basis M.y _),
    rd_basis]
  refine (conjE_eq_of g M.hg _ (fun c => c + c ⟨1, by have := M.hg; omega⟩ •
      Pi.single (⟨0, by have := M.hg; omega⟩ : Fin (2 * g)) 1) (fun c => ?_) (rd M.y x)).symm
  rw [splitE_apply, splitE_apply, GenGL.transL_apply]
  have h10 : (⟨1, by have := M.hg; omega⟩ : Fin (2 * g)) ≠ ⟨0, by have := M.hg; omega⟩ := by simp
  refine Prod.ext ?_ ?_
  · simp [Pi.single_apply, h10]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [blkC, Pi.single_apply, Fin.succ_ne_zero]

/-- `U_{y_j}` (Proposition 4.4(a)) modulo `p`: `c ↦ c + c₁ e_j + (∑ᵢ cᵢ ⟨yᵢ, y_j⟩) e₀` (`j ≥ 2`). -/
theorem u_mem (j : Fin (2 * g)) (hj : 2 ≤ j.val) :
    ∃ φ ∈ M.Γ, ∀ x, Integ M.y x → rd M.y (φ x) = rd M.y x +
      rd M.y x ⟨1, by have := M.hg; omega⟩ • Pi.single j 1 +
        (∑ i, rd M.y x i * ((formQ i j : ℤ) : ZMod p)) • Pi.single ⟨0, by have := M.hg; omega⟩ 1 := by
  obtain ⟨-, hU⟩ := evenMoves_of_realizes (by have := M.hg; omega) M.Γ M.y M.hR
  obtain ⟨γ, hγ, hγy⟩ := hU j hj
  refine ⟨γ, hγ, fun x hx => ?_⟩
  have hv : ∀ i, Integ M.y (γ (M.y i)) := fun i => M.hΓ1 γ hγ _ (integ_basis M.y i)
  rw [rd_apply_of_basis M.y γ (le_refl 1) (fun i => γ (M.y i)) hv
    (fun i l => by simp [norm_nonneg]) x hx]
  have hrdv : ∀ i, rd M.y (γ (M.y i)) = Pi.single i 1 +
      ((formQ i ⟨0, by have := M.hg; omega⟩ : ℤ) : ZMod p) • Pi.single j 1 +
        ((formQ i j : ℤ) : ZMod p) • Pi.single ⟨0, by have := M.hg; omega⟩ 1 := by
    intro i
    rw [hγy i, rd_add M.y (integ_add M.y (integ_basis M.y _)
        (integ_smul M.y (norm_formQ_le _ _) (integ_basis M.y _))) (integ_smul M.y (norm_formQ_le _ _)
        (integ_basis M.y _)),
      rd_add M.y (integ_basis M.y _) (integ_smul M.y (norm_formQ_le _ _) (integ_basis M.y _)),
      rd_smul M.y (norm_formQ_le _ _) (integ_basis M.y _), rd_smul M.y (norm_formQ_le _ _) (integ_basis M.y _),
      rd_basis, rd_basis, rd_basis, red_intCast, red_intCast]
  simp only [hrdv, smul_add, Finset.sum_add_distrib, smul_smul]
  have hsum1 : ∑ i, rd M.y x i • (Pi.single i 1 : Fin (2 * g) → ZMod p) = rd M.y x := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hq0 : ∀ i : Fin (2 * g), ((formQ i ⟨0, by have := M.hg; omega⟩ : ℤ) : ZMod p) =
      if i = ⟨1, by have := M.hg; omega⟩ then 1 else 0 := by
    intro i
    by_cases hi : i.val = 1
    · have e : i = ⟨1, by have := M.hg; omega⟩ := Fin.ext hi
      rw [if_pos e, e]
      simp [formQ]
    · rw [if_neg (fun h => hi (congrArg Fin.val h))]
      unfold formQ
      rw [if_neg, if_neg]
      · simp
      · simp only [not_and]; intro _; simp; omega
      · simp only [not_and]; intro _; simp
  rw [hsum1, ← Finset.sum_smul, ← Finset.sum_smul]
  simp only [smul_eq_mul, hq0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- For a block index `k` (the index `k + 2` of `Λ/pΛ`), an index `j ≥ 2` and a sign `s = ±1` with
`∑ᵢ cᵢ ⟨yᵢ, y_j⟩ = s c_{k+2}`. -/
theorem exists_partner (k : Fin (2 * (g - 1))) :
    ∃ (j : Fin (2 * g)) (hj : 2 ≤ j.val) (s : ZMod p), s ≠ 0 ∧ ∀ c : Fin (2 * g) → ZMod p,
      ∑ i, c i * ((formQ i j : ℤ) : ZMod p) = s * c ⟨k.val + 2, by have := M.hg; omega⟩ := by
  have hk := k.2
  rcases Nat.even_or_odd k.val with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- `k + 2` even: `j = k + 3`, `⟨y_{k+2}, y_{k+3}⟩ = -1`
    refine ⟨⟨k.val + 3, by omega⟩, by simp, -1, neg_ne_zero.mpr one_ne_zero, fun c => ?_⟩
    rw [Finset.sum_eq_single ⟨k.val + 2, by omega⟩]
    · simp [formQ]; omega
    · intro i _ hi
      have hi' : i.val ≠ k.val + 2 := fun h => hi (Fin.ext h)
      have : formQ i ⟨k.val + 3, by omega⟩ = 0 := by
        unfold formQ
        rw [if_neg, if_neg] <;> simp <;> omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- `k + 2` odd: `j = k + 1`, `⟨y_{k+2}, y_{k+1}⟩ = 1`
    refine ⟨⟨k.val + 1, by omega⟩, by simp; omega, 1, one_ne_zero, fun c => ?_⟩
    rw [Finset.sum_eq_single ⟨k.val + 2, by omega⟩]
    · simp [formQ]; omega
    · intro i _ hi
      have hi' : i.val ≠ k.val + 2 := fun h => hi (Fin.ext h)
      have : formQ i ⟨k.val + 1, by omega⟩ = 0 := by
        unfold formQ
        rw [if_neg, if_neg] <;> simp <;> omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The subgroup of `GL(W/pW)` whose elements, extended by the identity on `ȳ₂`, lie in the image. -/
abbrev GW : Subgroup ((Fin (2 * (g - 1) + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * (g - 1) + 1) → ZMod p)) :=
  (M.image.comap (conjE g M.hg)).comap (extHom (p := p) (Fin (2 * (g - 1) + 1) → ZMod p))

theorem mem_GW_iff (A : (Fin (2 * (g - 1) + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * (g - 1) + 1) → ZMod p)) :
    A ∈ M.GW ↔ conjE g M.hg (GenGL.extL A) ∈ M.image := by
  rw [Subgroup.mem_comap, Subgroup.mem_comap, extHom_apply]

/-- Step (1) of the proof of Theorem 6.22: `GL(H)` (fixing `ȳ₁`, `ȳ₂`) is in the image. -/
theorem extHE_mem (A : (Fin (2 * (g - 1)) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * (g - 1)) → ZMod p)) :
    extHE (2 * (g - 1)) A ∈ M.GW := by
  have hF : ∃ lam : ZMod p, lam ≠ 0 ∧ lam ≠ 1 := by
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun h => two_ne_zero_zmod M.hp ?_⟩
    linear_combination -h
  have htop : M.GW.comap (extHE (2 * (g - 1))) = ⊤ :=
    GenGL.eq_top_of_symplectic Symp.omegaForm Symp.omegaForm_isAlt Symp.omegaForm_nondegenerate _
      (fun v a => by rw [Subgroup.mem_comap, mem_GW_iff]; exact M.transvH_mem v a)
      (Pi.single (Symp.ev (⟨0, by have := M.hg; omega⟩ : Fin (g - 1))) 1)
      (-Pi.single (Symp.od (⟨0, by have := M.hg; omega⟩ : Fin (g - 1))) 1) (omegaH_u0_v0 M.hg)
      (fun lam hlam => by rw [Subgroup.mem_comap, mem_GW_iff]; exact M.dilH_mem lam hlam) hF
  have h : A ∈ M.GW.comap (extHE (2 * (g - 1))) := by rw [htop]; exact Subgroup.mem_top A
  exact h

/-- Step (3) of the proof of Theorem 6.22: `ȳ₁ ↦ ȳ₁ + c h` (`h` the basis vector of block index `k`),
i.e. the elementary transvection `x ↦ x + c x₀ e_{k+1}` of `W/pW`, is in the image. -/
theorem elem_succ_zero_mem (k : Fin (2 * (g - 1))) (c : ZMod p) :
    GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord 0)
      (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) k.succ)
      (by simp [Pi.single_apply, Fin.succ_ne_zero]) ∈ M.GW := by
  by_cases hc : c = 0
  · have : GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord 0)
        (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) k.succ)
        (by simp [Pi.single_apply, Fin.succ_ne_zero]) = 1 := by
      ext w i; simp [hc]
    rw [this]; exact M.GW.one_mem
  have hm : 0 < 2 * (g - 1) := by have := M.hg; omega
  have hu : (Pi.single (⟨0, hm⟩ : Fin (2 * (g - 1))) (1 : ZMod p) : Fin (2 * (g - 1)) → ZMod p) ≠ 0 := by
    intro h; have := congrFun h ⟨0, hm⟩; simp at this
  have hv : (c • Pi.single k (1 : ZMod p) : Fin (2 * (g - 1)) → ZMod p) ≠ 0 := by
    intro h; have := congrFun h k; simp [hc] at this
  obtain ⟨A, hA⟩ := GenGL.exists_equiv_apply_eq (F := ZMod p) hu hv
  have hS : GenGL.transvF (LinearMap.proj 0 : (Fin (2 * (g - 1) + 1) → ZMod p) →ₗ[ZMod p] ZMod p)
      (Pi.single (⟨0, hm⟩ : Fin (2 * (g - 1))).succ 1) (by simp) ∈ M.GW := by
    rw [mem_GW_iff]; exact M.shear_mem
  have key : GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord 0)
      (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) k.succ)
      (by simp [Pi.single_apply, Fin.succ_ne_zero]) =
      extHE (2 * (g - 1)) A * GenGL.transvF (LinearMap.proj 0 : (Fin (2 * (g - 1) + 1) → ZMod p) →ₗ[ZMod p] ZMod p)
        (Pi.single (⟨0, hm⟩ : Fin (2 * (g - 1))).succ 1) (by simp) * (extHE (2 * (g - 1)) A)⁻¹ := by
    ext w i
    rw [← Fin.cons_self_tail w]
    simp only [LinearEquiv.mul_apply, extHE_inv_cons, GenGL.transvF_apply, LinearMap.proj_apply,
      Fin.cons_zero, basisFun_coord_cons_zero, Pi.basisFun_apply]
    rw [← fin_cons_add_smul_single (w 0) (w 0) (A.symm (Fin.tail w)) ⟨0, hm⟩, extHE_cons, map_add,
      map_smul, LinearEquiv.apply_symm_apply, hA]
    simp only [smul_smul]
    rw [fin_cons_add_smul_single]
  rw [key]
  exact M.GW.mul_mem (M.GW.mul_mem (M.extHE_mem A) hS) (M.GW.inv_mem (M.extHE_mem A))

/-- The translations by the basis vectors of `W/pW` are in the image. -/
theorem transL_mem (l : Fin (2 * (g - 1) + 1)) :
    GenGL.transL (Pi.single l 1 : Fin (2 * (g - 1) + 1) → ZMod p) ∈ M.image.comap (conjE g M.hg) := by
  have h0 : GenGL.transL (Pi.single 0 1 : Fin (2 * (g - 1) + 1) → ZMod p) ∈ M.image.comap (conjE g M.hg) :=
    Subgroup.mem_comap.mpr M.ta_mem
  refine Fin.cases h0 (fun k => ?_) l
  have hE := M.elem_succ_zero_mem k 1
  rw [mem_GW_iff] at hE
  have hE' := Subgroup.mem_comap.mpr hE
  have hconj := (M.image.comap (conjE g M.hg)).mul_mem
    ((M.image.comap (conjE g M.hg)).mul_mem hE' h0) ((M.image.comap (conjE g M.hg)).inv_mem hE')
  rw [extL_conj_transL] at hconj
  have hval : (GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord 0)
      ((1 : ZMod p) • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) k.succ)
      (by simp [Pi.single_apply, Fin.succ_ne_zero])) (Pi.single 0 1) =
      Pi.single 0 1 + Pi.single k.succ 1 := by
    simp
  rw [hval] at hconj
  have := (M.image.comap (conjE g M.hg)).mul_mem hconj ((M.image.comap (conjE g M.hg)).inv_mem h0)
  rwa [transL_inv, transL_mul_transL, add_neg_cancel_comm] at this

/-- Step (4) of the proof of Theorem 6.22 (from the `U_w` of Proposition 4.4(a)): for each block index
`k` some `x ↦ x + s x_{k+1} e₀` (`s ≠ 0`) is in the image. -/
theorem elem_zero_succ_mem_sign (k : Fin (2 * (g - 1))) :
    ∃ s : ZMod p, s ≠ 0 ∧ GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord k.succ)
      (s • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0)
      (by simp [Pi.single_apply, Fin.succ_ne_zero]) ∈ M.GW := by
  obtain ⟨j, hj, s, hs, hsum⟩ := M.exists_partner k
  obtain ⟨φ, hφ, hφx⟩ := M.u_mem j hj
  refine ⟨s, hs, ?_⟩
  have hjm : j.val - 2 < 2 * (g - 1) := by have := j.2; omega
  set J : Fin (2 * (g - 1) + 1) := (⟨j.val - 2, hjm⟩ : Fin (2 * (g - 1))).succ with hJ
  set E := GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord k.succ)
      (s • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0)
      (by simp [Pi.single_apply, Fin.succ_ne_zero]) with hE
  have hX : GenGL.transL (Pi.single J 1 : Fin (2 * (g - 1) + 1) → ZMod p) * GenGL.extL E ∈
      M.image.comap (conjE g M.hg) := by
    rw [Subgroup.mem_comap]
    refine ⟨φ, hφ, fun x hx => ?_⟩
    rw [hφx x hx, hsum]
    refine (conjE_eq_of g M.hg _ (fun c => c + c ⟨1, by have := M.hg; omega⟩ • Pi.single j 1 +
        (s * c ⟨k.val + 2, by have := M.hg; omega⟩) • Pi.single ⟨0, by have := M.hg; omega⟩ 1)
      (fun c => ?_) (rd M.y x)).symm
    have hj1 : j ≠ ⟨1, by have := M.hg; omega⟩ := by intro h; rw [h] at hj; simp at hj
    have hj0 : j ≠ ⟨0, by have := M.hg; omega⟩ := by intro h; rw [h] at hj; simp at hj
    have h10 : (⟨1, by have := M.hg; omega⟩ : Fin (2 * g)) ≠ ⟨0, by have := M.hg; omega⟩ := by simp
    rw [splitE_apply, splitE_apply, LinearEquiv.mul_apply, extL_apply', GenGL.transL_apply, hE,
      GenGL.transvF_apply, basisFun_coord_cons_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hj1.symm, h10, if_false,
      mul_zero, add_zero, Pi.basisFun_apply, blkC_add, blkC_smul,
      blkC_single j hj, blkC_single_lt (⟨0, by have := M.hg; omega⟩ : Fin (2 * g)) (by simp),
      smul_zero]
    refine Prod.ext (by simp [Ne.symm hj1, Ne.symm h10]) ?_
    simp only
    rw [smul_smul, cons_add_smul_zero, ← fin_cons_add_smul_single]
    congr 1
    simp [blkC, Ne.symm hj0, mul_comm]
  have hT := (M.image.comap (conjE g M.hg)).mul_mem
    ((M.image.comap (conjE g M.hg)).inv_mem (M.transL_mem J)) hX
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hT
  rw [mem_GW_iff]
  exact hT

/-- Step (4), all coefficients: `x ↦ x + c x_{k+1} e₀` is in the image (conjugate the element of
`elem_zero_succ_mem_sign` by a dilation of the coordinate `k + 1`, which is in `GL(H)`). -/
theorem elem_zero_succ_mem (k : Fin (2 * (g - 1))) (c : ZMod p) :
    GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord k.succ)
      (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0)
      (by simp [Pi.single_apply, Fin.succ_ne_zero]) ∈ M.GW := by
  by_cases hc : c = 0
  · have : GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord k.succ)
        (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0)
        (by simp [Pi.single_apply, Fin.succ_ne_zero]) = 1 := by
      ext w i; simp [hc]
    rw [this]; exact M.GW.one_mem
  obtain ⟨s, hs, hE⟩ := M.elem_zero_succ_mem_sign k
  have hμ : c * s⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hs)
  set D := extHE (2 * (g - 1)) (GenGL.dilF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1)))).coord k)
    ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1)))) k) (by simp) (c * s⁻¹) hμ) with hD
  have hDmem : D ∈ M.GW := M.extHE_mem _
  have key : GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord k.succ)
      (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0)
      (by simp [Pi.single_apply, Fin.succ_ne_zero]) =
      D⁻¹ * GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord k.succ)
        (s • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0)
        (by simp [Pi.single_apply, Fin.succ_ne_zero]) * D := by
    ext w i
    rw [← Fin.cons_self_tail w]
    simp only [LinearEquiv.mul_apply, hD, extHE_cons, GenGL.transvF_apply, basisFun_coord_cons_succ,
      Pi.basisFun_apply, smul_smul, cons_add_smul_zero, extHE_inv_cons, LinearEquiv.symm_apply_apply]
    congr 2
    simp only [GenGL.dilF_apply, Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    field_simp
    ring
  rw [key]
  exact M.GW.mul_mem (M.GW.mul_mem (M.GW.inv_mem hDmem) hE) hDmem

/-- Step (5) of the proof of Theorem 6.22: `GL(W/pW)` (extended by the identity on `ȳ₂`) is in the image. -/
theorem GW_eq_top : M.GW = ⊤ := by
  refine GenGL.eq_top_of_elementary (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) M.GW
    (fun i j hij c => ?_) (fun i lam hlam => ?_)
  · revert hij
    refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i
    · refine Fin.cases (fun hij' => absurd rfl hij') (fun j' _ => M.elem_zero_succ_mem j' c) j hij
    · refine Fin.cases (fun _ => M.elem_succ_zero_mem i' c) (fun j' hij' => ?_) j hij
      have hij'' : i' ≠ j' := fun h => hij' (by rw [h])
      have e : GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord j'.succ)
          (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) i'.succ)
          (by simp [Pi.single_apply, Ne.symm hij']) =
          extHE (2 * (g - 1)) (GenGL.transvF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1)))).coord j')
            (c • (Pi.basisFun (ZMod p) (Fin (2 * (g - 1)))) i') (by simp [Pi.single_apply, Ne.symm hij''])) := by
        ext w l
        rw [← Fin.cons_self_tail w]
        simp only [extHE_cons, GenGL.transvF_apply, Module.Basis.coord_apply,
          Pi.basisFun_repr, Pi.basisFun_apply, Fin.cons_succ, smul_smul]
        rw [fin_cons_add_smul_single]
      rw [e]
      exact M.extHE_mem _
  · refine Fin.cases ?_ (fun i' => ?_) i
    · have e : GenGL.dilF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord 0)
          ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) 0) (by simp) lam hlam =
          GenGL.dilF (LinearMap.proj 0 : (Fin (2 * (g - 1) + 1) → ZMod p) →ₗ[ZMod p] ZMod p)
            (Pi.single 0 1) (by simp) lam hlam := by
        ext w l; simp
      rw [e, mem_GW_iff]
      exact M.dil0_mem lam hlam
    · have e : GenGL.dilF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))).coord i'.succ)
          ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1) + 1))) i'.succ) (by simp) lam hlam =
          extHE (2 * (g - 1)) (GenGL.dilF ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1)))).coord i')
            ((Pi.basisFun (ZMod p) (Fin (2 * (g - 1)))) i') (by simp) lam hlam) := by
        ext w l
        rw [← Fin.cons_self_tail w]
        simp only [extHE_cons, GenGL.dilF_apply, Module.Basis.coord_apply,
          Pi.basisFun_repr, Pi.basisFun_apply, Fin.cons_succ]
        rw [← fin_cons_add_smul_single]
      rw [e]
      exact M.extHE_mem _

/-- Theorem 6.22: the image of `Γ_K` in `GL(Λ/pΛ)` is `A_K`. -/
theorem thm622 : M.image = affK ⟨1, by have := M.hg; omega⟩ := by
  have hi : M.istar = ⟨1, by have := M.hg; omega⟩ := M.histar
  refine le_antisymm ?_ ?_
  · have h := M.toModPModel.image_le_affK
    rwa [hi] at h
  have hext : ∀ A : (Fin (2 * (g - 1) + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * (g - 1) + 1) → ZMod p),
      GenGL.extL A ∈ M.image.comap (conjE g M.hg) := by
    intro A
    have h : A ∈ M.GW := by rw [M.GW_eq_top]; exact Subgroup.mem_top A
    rw [mem_GW_iff] at h
    exact Subgroup.mem_comap.mpr h
  have hne : (Pi.single 0 (1 : ZMod p) : Fin (2 * (g - 1) + 1) → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have haff : GenGL.affGrp (F := ZMod p) (Fin (2 * (g - 1) + 1) → ZMod p) ≤ M.image.comap (conjE g M.hg) :=
    GenGL.affGrp_le _ hext _ hne (M.transL_mem 0)
  intro gb hgb
  let gb' := (splitE g M.hg).symm.trans (gb.trans (splitE g M.hg))
  have hgb' : gb' ∈ GenGL.affGrp (F := ZMod p) (Fin (2 * (g - 1) + 1) → ZMod p) := by
    intro x
    have h1 : ((splitE g M.hg).symm x) ⟨1, by have := M.hg; omega⟩ = x.1 := by
      have := congrArg Prod.fst ((splitE g M.hg).apply_symm_apply x)
      rwa [splitE_apply] at this
    show (splitE g M.hg (gb ((splitE g M.hg).symm x))).1 = x.1
    rw [splitE_apply]
    exact (hgb ((splitE g M.hg).symm x)).trans h1
  have h := haff hgb'
  have e : conjE g M.hg gb' = gb := by
    ext c i
    show (splitE g M.hg).symm (gb' (splitE g M.hg c)) i = gb c i
    simp only [gb', LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [← e]
  exact h

/-- Corollary 6.23 (even degree `d ≥ 4`). -/
theorem cor623 (L : Submodule ℤ_[p] V) (h₁ : lattP M.y ≤ L) (h₂ : L ≤ lattL M.y) :
    (∀ γ ∈ M.Γ, ∀ x ∈ L, γ x ∈ L) ↔
      (L = lattP M.y ∨ L = lattW M.y ⟨1, by have := M.hg; omega⟩ ⊔ lattP M.y ∨ L = lattL M.y) := by
  have h := M.stable_lattices (by rw [M.thm622, M.histar]) L h₁ h₂
  rwa [M.histar] at h

end EvenModP

/-! ## From `EvenLevel` -/

section FromLevel

variable {s : ℕ} {R : Type*} [Ring R] [Algebra (ZMod (p ^ s)) R]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {g : ℕ}

/-- `diagH` from Proposition 6.17 (pair `(y₃, y₄)`) and Lemma 6.18 with `μ = 1`. -/
theorem diagH_of_level (L : EvenLevel p s R M₁ M₂ V g) (hg : 1 < g)
    (units : ∀ lam mu : ZMod p, lam ≠ 0 → mu ≠ 0 →
      ∃ a : Rˣ, castP p L.hs (L.ε a) = lam ∧ castP p L.hs (L.χ₀ a) = mu) :
    ∀ lam : ZMod p, lam ≠ 0 → ∃ φ ∈ L.Γ, ∀ x, Integ L.y x →
      rd L.y (φ x) = scaleAt ⟨2, by omega⟩ ⟨3, by omega⟩ lam 1 (rd L.y x) := by
  intro lam hlam
  obtain ⟨a, ha1, ha2⟩ := units lam 1 hlam one_ne_zero
  have hi : (⟨1, hg⟩ : Fin g) ≠ ⟨0, L.hg⟩ := by simp
  obtain ⟨φ, hφ, h1, h2, h3⟩ := L.prop617 ⟨1, hg⟩ hi a
  have e2 : Symp.ev (⟨1, hg⟩ : Fin g) = ⟨2, by omega⟩ := Fin.ext rfl
  have e3 : Symp.od (⟨1, hg⟩ : Fin g) = ⟨3, by omega⟩ := Fin.ext rfl
  rw [e2] at h1 h3
  rw [e3] at h2 h3
  have h23 : (⟨2, by omega⟩ : Fin (2 * g)) ≠ ⟨3, by omega⟩ := by simp
  let c : Fin (2 * g) → ZMod (p ^ s) := fun l =>
    if l = ⟨2, by omega⟩ then L.ε a else if l = ⟨3, by omega⟩ then L.ε (L.dag ((a⁻¹ : Rˣ) : R)) else 1
  have hn : 2 ≤ p ^ s := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos L.hs
  have hc : ∀ l, CongrPow L.y s (φ (L.y l)) (liftS p (c l) • L.y l) := by
    intro l
    by_cases hl2 : l = ⟨2, by omega⟩
    · subst hl2; simpa [c] using h1
    · by_cases hl3 : l = ⟨3, by omega⟩
      · subst hl3; simpa [c, Ne.symm h23] using h2
      · simpa [c, hl2, hl3, liftS_one hn] using h3 l hl2 hl3
  have hinv : castP p L.hs (L.ε (L.dag ((a⁻¹ : Rˣ) : R))) = 1 := by
    have h := GroupRing.eps_dag_inv_mul L.ε L.χ₀ L.dag L.hdag_eps a
    have h' := congrArg (castP p L.hs) h
    rw [map_mul, map_one, ha2, mul_one] at h'
    exact h'
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [rd_apply_diag L.y φ L.hs c hc x hx]
  funext l
  simp only [scaleAt, c]
  by_cases hl2 : l = ⟨2, by omega⟩
  · simp [hl2, ha1]
  · by_cases hl3 : l = ⟨3, by omega⟩
    · simp [hl3, Ne.symm h23, hinv]
    · simp [hl2, hl3, map_one]

/-- `dil1` from Proposition 6.21(a) and Lemma 6.18 (`χ₀^{(s)}(a) = 1`). -/
theorem dil1_of_level (L : EvenLevel p s R M₁ M₂ V g)
    (units1 : ∀ lam : ZMod p, lam ≠ 0 → ∃ a : Rˣ, castP p L.hs (L.ε a) = lam ∧ L.χ₀ a = 1) :
    ∀ lam : ZMod p, lam ≠ 0 → ∃ φ ∈ L.Γ, ∀ x, Integ L.y x →
      rd L.y (φ x) = scaleAt ⟨0, by have := L.hg; omega⟩ ⟨1, by have := L.hg; omega⟩ lam 1 (rd L.y x) := by
  intro lam hlam
  obtain ⟨a, ha1, ha2⟩ := units1 lam hlam
  obtain ⟨φ, hφ, h1, h2⟩ := L.prop621a a ha2
  have e0 : Symp.ev (⟨0, L.hg⟩ : Fin g) = ⟨0, by have := L.hg; omega⟩ := Fin.ext rfl
  rw [e0] at h1 h2
  let c : Fin (2 * g) → ZMod (p ^ s) := fun l => if l = ⟨0, by have := L.hg; omega⟩ then L.ε a else 1
  have hn : 2 ≤ p ^ s := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos L.hs
  have hc : ∀ l, CongrPow L.y s (φ (L.y l)) (liftS p (c l) • L.y l) := by
    intro l
    by_cases hl : l = ⟨0, by have := L.hg; omega⟩
    · subst hl; simpa [c] using h1
    · simpa [c, hl, liftS_one hn] using h2 l hl
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [rd_apply_diag L.y φ L.hs c hc x hx]
  funext l
  simp only [scaleAt, c]
  by_cases hl : l = ⟨0, by have := L.hg; omega⟩
  · simp [hl, ha1]
  · by_cases hl1 : l = ⟨1, by have := L.hg; omega⟩
    · simp [hl, hl1, map_one]
    · simp [hl, hl1, map_one]

/-- `shear` from Proposition 6.21(b), with `c = (ρ₀ - t)/(1 - t)`. -/
theorem shear_of_level (L : EvenLevel p s R M₁ M₂ V g) (hg : 1 < g) (ρ₀ : R) (t : ZMod (p ^ s))
    (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t) :
    ∃ φ ∈ L.Γ, ∀ x, Integ L.y x →
      rd L.y (φ x) = rd L.y x + rd L.y x ⟨0, by omega⟩ • Pi.single (⟨2, by omega⟩ : Fin (2 * g)) 1 := by
  set c : R := ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) • (ρ₀ - t • 1) with hcdef
  obtain ⟨hc0, hc1⟩ := GroupRing.c_spec_unit L.ε L.χ₀ ρ₀ t u hu hε hχ
  rw [← hcdef] at hc0 hc1
  obtain ⟨φ, hφ, h0, hi⟩ := L.prop621b hg c hc0 hc1
  have e0 : Symp.ev (⟨0, L.hg⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext rfl
  have e2 : Symp.ev (⟨1, hg⟩ : Fin g) = ⟨2, by omega⟩ := Fin.ext rfl
  rw [e0, e2] at h0
  rw [e0] at hi
  set i₀ : Fin (2 * g) := ⟨0, by omega⟩ with hi₀
  set i₂ : Fin (2 * g) := ⟨2, by omega⟩ with hi₂
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
  refine ⟨φ, hφ, fun x hx => ?_⟩
  let v : Fin (2 * g) → V := fun l => if l = i₀ then L.y i₀ + L.y i₂ else L.y l
  have hv : ∀ l, Integ L.y (v l) := by
    intro l
    by_cases hl : l = i₀
    · simp only [v, hl, if_true]; exact integ_add L.y (integ_basis L.y _) (integ_basis L.y _)
    · simp only [v, hl, if_false]; exact integ_basis L.y _
  have hc : ∀ l, CongrPow L.y s (φ (L.y l)) (v l) := by
    intro l
    by_cases hl : l = i₀
    · subst hl; simpa [v] using h0
    · simpa [v, hl] using hi l hl
  rw [rd_apply_of_basis L.y φ L.hs v hv hc x hx]
  funext l
  simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ i₀)]
  simp only [if_true, rd_add L.y (integ_basis L.y _) (integ_basis L.y _), rd_basis, Pi.add_apply]
  have hrest : ∑ i ∈ Finset.univ \ {i₀}, rd L.y x i * rd L.y (if i = i₀ then L.y i₀ + L.y i₂ else L.y i) l =
      ∑ i ∈ Finset.univ \ {i₀}, rd L.y x i * (Pi.single i 1 : Fin (2 * g) → ZMod p) l := by
    refine Finset.sum_congr rfl (fun i hi' => ?_)
    have hi0 : i ≠ i₀ := by simpa using hi'
    rw [if_neg hi0, rd_basis]
  rw [hrest]
  have hsum : ∀ (f : Fin (2 * g) → ZMod p), ∑ i, f i * (Pi.single i 1 : Fin (2 * g) → ZMod p) l = f l := by
    intro f
    rw [Finset.sum_eq_single l (fun i _ hi => by simp [Pi.single_apply, Ne.symm hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have htot := hsum (rd L.y x)
  rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ i₀)] at htot
  rw [mul_add, ← htot]
  ring

/-- Theorem 6.22 from the inputs. -/
theorem thm622_of_inputs (L : EvenLevel p s R M₁ M₂ V g) (hp : p ≠ 2) (hg : 1 < g)
    (τ : V →ₗ[ℚ_[p]] ℚ_[p]) (hΓ2 : ∀ γ ∈ L.Γ, ∀ x, τ (γ x) = τ x)
    (hker : ∀ i, i ≠ ⟨1, by omega⟩ → τ (L.y i) = 0) (hτ : τ (L.y ⟨1, by omega⟩) ≠ 0)
    (kondoT : ∀ v : V, (∀ i : Fin (2 * g), i.val < 2 → L.y.repr v i = 0) → (∀ i, ‖L.y.repr v i‖ ≤ 1) →
      ∀ a : ℤ_[p], ∃ γ ∈ L.Γ, ∀ x, γ x = x + ((a : ℚ_[p]) * blockForm L.y x v) • v)
    (hR : RealizesEven L.Γ L.y (by omega))
    (units : ∀ lam mu : ZMod p, lam ≠ 0 → mu ≠ 0 →
      ∃ a : Rˣ, castP p L.hs (L.ε a) = lam ∧ castP p L.hs (L.χ₀ a) = mu)
    (units1 : ∀ lam : ZMod p, lam ≠ 0 → ∃ a : Rˣ, castP p L.hs (L.ε a) = lam ∧ L.χ₀ a = 1)
    (ρ₀ : R) (t : ZMod (p ^ s)) (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t)
    (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t)
    (gb : (Fin (2 * g) → ZMod p) ≃ₗ[ZMod p] (Fin (2 * g) → ZMod p)) :
    gb ∈ affK ⟨1, by omega⟩ ↔ ∃ γ ∈ L.Γ, ∀ x, Integ L.y x → rd L.y (γ x) = gb (rd L.y x) := by
  let M : EvenModP p V g :=
    { Γ := L.Γ, y := L.y, τ := τ, istar := ⟨1, by omega⟩, hΓ1 := L.hΓ1, hΓ2 := hΓ2, hker := hker,
      hτ := hτ, hp := hp, hg := hg, histar := rfl, kondoT := kondoT,
      diagH := diagH_of_level L hg units, dil1 := dil1_of_level L units1,
      shear := shear_of_level L hg ρ₀ t u hu hε hχ, hR := hR }
  rw [← M.thm622]
  exact Iff.rfl

end FromLevel

end LogShellEdge
