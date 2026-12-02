import OMAReductions.R_oeis_a280745_R1

/-! Authors: @yousizaitianqiong -/

open OMA.S_oeis_a280745

namespace OMA.R_oeis_a280745_R1_H2_R1

/-- Greedy minimality among unused positive values with the same prime divisors. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), IsLexEarliest a → ∀ n y : ℕ, 1 ≤ n → 0 < y →
    (∀ q : ℕ, q.Prime → (q ∣ a n ↔ q ∣ y)) →
    (∀ i, 1 ≤ i → i < n → a i ≠ y) → a n ≤ y

/-- The left neighbor of a block-final prime has the prime divisors of its double. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), IsLexEarliest a → ∀ k : ℕ, 2 ≤ k → (a k).Prime →
    Nat.Coprime (a k) (a (k + 1)) →
    ∀ q : ℕ, q.Prime → (q ∣ a (k - 1) ↔ q ∣ 2 * a k)

/-- The double of a block-final prime is still unused before its left neighbor. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℕ), IsLexEarliest a → ∀ k : ℕ, 2 ≤ k → (a k).Prime →
    Nat.Coprime (a k) (a (k + 1)) → ∀ i, 1 ≤ i → i < k - 1 → a i ≠ 2 * a k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a280745_R1.H2 := by
  intro greedy factors fresh a ha k hk hp hc
  exact greedy a ha (k - 1) (2 * a k) (by omega) (Nat.mul_pos (by decide) hp.pos)
    (factors a ha k hk hp hc) (fresh a ha k hk hp hc)

end OMA.R_oeis_a280745_R1_H2_R1
