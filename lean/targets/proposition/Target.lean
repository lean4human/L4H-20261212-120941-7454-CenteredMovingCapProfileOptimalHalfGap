import Mathlib

def wishpool_target_prop : Prop :=
    ∀ A b D : ℝ, 0 < A → 0 < b → 0 < D →
    let k := (3 * b / (2 * A)) ^ ((5 : ℝ)⁻¹)
    let F (w y : ℝ) :=
      A * y^2 + b / y^3 + D * ((max 0 (y - w))^2 - (max 0 (-w))^2)
    ∃ z : ℝ → ℝ,
      (∀ w : ℝ,
        0 < z w ∧
        (∀ y > 0, (2 * y^4 * (A * y + D * max 0 (y - w)) = 3 * b) ↔ y = z w) ∧
        (∀ y > 0, (∀ t > 0, F w y ≤ F w t) ↔ y = z w) ∧
        (∀ y > 0, A * (y - z w)^2 ≤ F w y - F w (z w)) ∧
        (k ≤ w → z w = k) ∧
        (w < k → max 0 w < z w ∧ z w < k)) ∧
      (∀ w₁ w₂ : ℝ, w₁ ≤ w₂ →
        0 ≤ z w₂ - z w₁ ∧ z w₂ - z w₁ ≤ D * (w₂ - w₁) / (A + D))
