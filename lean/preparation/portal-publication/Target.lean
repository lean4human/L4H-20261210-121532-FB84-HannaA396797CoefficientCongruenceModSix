import Mathlib

open PowerSeries

/-- The zeroth iterate is X. Each successor substitutes A for X. -/
noncomputable def A396797.iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => (A396797.iterate A k).subst A

def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ,
    constantCoeff A = 0 →
    A = X + A396797.iterate A 3 * A396797.iterate A 4 →
    ∀ n : ℕ, 1 ≤ n → coeff n A % 6 = 1
