import Mathlib

def wishpool_target_prop : Prop :=
  let a : ℕ → ℤ := fun n =>
    Int.ofNat (Nat.card { A : Fin (n + 1) → Fin 2 → Fin 7 //
      ∀ i : Fin n,
        Int.natAbs
          ((Int.ofNat (A i.castSucc 0).val + Int.ofNat (A i.succ 1).val) -
            (Int.ofNat (A i.castSucc 1).val + Int.ofNat (A i.succ 0).val)) = 7 })
  ∀ n : ℕ, 7 ≤ n →
    a n = 28 * a (n - 2) - 252 * a (n - 4) + 720 * a (n - 6)
