import FormalConjectures.ErdosProblems.«826»

-- Reduction Erdos826.erdos_826.R3 of Erdős Problem 826
-- Credit: @malexbrunken
--
-- The bound `τ(n + k) ≤ C k` is only hard for short shifts. For `k * k ≥ n` it holds
-- unconditionally with `C = 2`: pairing each divisor `d` of `m` with `m / d` gives
-- `τ(m) ≤ 2 √m`, and `n + k ≤ k² + k < (k + 1)²`.
--
-- * `H1` (elementary): `τ(n + k) ≤ 2 k` whenever `1 ≤ k` and `n ≤ k * k`.
-- * `H2` (open core): there is a natural `C > 0` and infinitely many `n` with
--   `τ(n + k) ≤ C k` for every `1 ≤ k` with `k * k < n` (the short window, which still
--   contains `k = 1, 2, …`; the best known result, by Lau, gives a polynomial bound `k ^ C`).
--
-- `main` takes the real constant `max C 2`.

/-! Reduction of Erdős Problem 826 to its short-window core. -/

namespace OMA.R_Erdos826_erdos_826_R3

open scoped ArithmeticFunction.sigma

/-- Long shifts (elementary): `τ(n + k) ≤ 2 k` whenever `1 ≤ k` and `n ≤ k * k`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → n ≤ k * k → σ 0 (n + k) ≤ 2 * k

/-- Short-window core (open): a natural `C > 0` and infinitely many `n` such that
`τ(n + k) ≤ C k` for every `k ≥ 1` with `k * k < n`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ { n : ℕ | ∀ k : ℕ, 1 ≤ k → k * k < n → σ 0 (n + k) ≤ C * k }.Infinite

theorem main : H1 → H2 → type_of% @Erdos826.erdos_826 := by
  rintro h1 ⟨C, -, hinf⟩
  refine ⟨((max C 2 : ℕ) : ℝ), by positivity, hinf.mono ?_⟩
  intro n hn k hk
  have hle : σ 0 (n + k) ≤ max C 2 * k := by
    rcases lt_or_ge (k * k) n with h | h
    · exact (hn k hk h).trans (Nat.mul_le_mul_right k (le_max_left C 2))
    · exact (h1 n k hk h).trans (Nat.mul_le_mul_right k (le_max_right C 2))
  exact_mod_cast hle

end OMA.R_Erdos826_erdos_826_R3
