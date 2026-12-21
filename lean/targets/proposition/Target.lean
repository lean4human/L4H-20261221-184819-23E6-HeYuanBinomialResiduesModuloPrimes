import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (a b p : ℕ), 0 < b → b < a → Nat.Prime p → ¬ (p ∣ a) →
    ∀ (r : ℕ), r < p →
      ((∃ n : ℕ, 0 < n ∧ Nat.choose (a * n) (b * n) % p = r) ↔
        (∃ m : ℕ, 0 < m ∧ m < p ^ (2 * a * b * p) ∧
          Nat.choose (a * m) (b * m) % p = r))
