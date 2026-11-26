import LogShellEdge.Level
import LogShellEdge.MainTheorem

/-!
# Corollary 6.8 and Remark 6.9 for every `s(k)`

In version 1.1.0, `OddLattice.cor68` and `OddLattice.rem69` take the conclusion of Theorem 6.5 as the
hypothesis `OddLattice.lift`, which is available only for `s = 1`. Theorem 6.14 removes this condition:
for an `OddLevel` at any level `s ≥ 1` on the same `Γ` and the same basis `y`, the conclusion of
Theorem 6.5 modulo `pΛ` follows from `OddLevel.lift_of_thm614`, and the proofs of Corollary 6.8 and
Remark 6.9 apply unchanged.
-/

namespace LogShellEdge

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V]
  {s : ℕ} {R : Type*} [Ring R] [Algebra (ZMod (p ^ s)) R]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {g : ℕ}

namespace OddLattice

/-- Corollary 6.8 for every `s(k)`: the hypothesis `lift` of `OddLattice` is replaced by an `OddLevel`
(the setting of Theorem 6.14) on the same `Γ` and `y`. -/
theorem cor68_of_level (K : OddLattice p V g) (L : OddLevel p s R M₁ M₂ V g)
    (hΓ : L.Γ = K.Γ) (hy : L.y = K.y) (hg : 1 ≤ g) (ρ₀ : R) (t : ZMod (p ^ s))
    (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1) (hχ : L.χ₀ ρ₀ = t)
    (v : V) (hv1 : ∀ i, ‖K.y.repr v i‖ ≤ 1) (hprim : ∃ i, ‖K.y.repr v i‖ = 1) (hτv : K.τ v ≠ 0) :
    ∃ α ∈ K.Γ, ∀ c : ℚ_[p], α v ≠ c • v := by
  have hl := L.lift_of_thm614 (by omega) ρ₀ t u hu hε hχ
  rw [hΓ, hy] at hl
  let K' : OddLattice p V g := { K with s := 1, lift := fun _ _ => hl }
  exact K'.cor68 rfl hg v hv1 hprim hτv

/-- Remark 6.9 for every `s(k)`: some element of `Γ` moves `y_1`. -/
theorem rem69_of_level (K : OddLattice p V g) (L : OddLevel p s R M₁ M₂ V g)
    (hΓ : L.Γ = K.Γ) (hy : L.y = K.y) (hg : 1 ≤ g) (ρ₀ : R) (t : ZMod (p ^ s))
    (u : (ZMod (p ^ s))ˣ) (hu : (u : ZMod (p ^ s)) = 1 - t) (hε : L.ε ρ₀ = 1)
    (hχ : L.χ₀ ρ₀ = t) :
    ∃ φ ∈ K.Γ, φ (K.y 0) ≠ K.y 0 := by
  have hl := L.lift_of_thm614 (by omega) ρ₀ t u hu hε hχ
  rw [hΓ, hy] at hl
  let K' : OddLattice p V g := { K with s := 1, lift := fun _ _ => hl }
  exact K'.rem69 rfl hg

end OddLattice

end LogShellEdge
