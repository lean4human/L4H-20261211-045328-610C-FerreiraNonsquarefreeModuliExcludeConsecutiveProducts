import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let m := 2 * n + 1
    let a := (Finset.Icc 1 (4 * n + 2)).sum (fun k => k ^ (4 * n + 1) % m)
    ¬ Squarefree m → ∀ x : ℕ, 0 < x → a ≠ x * (x - 1)
