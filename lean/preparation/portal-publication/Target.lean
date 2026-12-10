import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ a E : ℕ → ℕ,
    E 0 = 1 →
    (∀ r : ℕ, 0 < r →
      (∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * ((2 * r).choose (2 * j) : ℤ) * (E (r - j) : ℤ)) = 0) →
    (∀ m : ℕ, 1 ≤ m →
      a (2 * m) = ∑ k ∈ Finset.Icc 1 m,
        (2 * m).choose (2 * k) * E (m - k) * 4 ^ (m - k)) →
    ∀ n : ℕ, 1 ≤ n → 5 ∣ a (4 * n)
