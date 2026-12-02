import OMAReductions.R_oeis_a280745_R1_H2_R1

/-! Authors: @yousizaitianqiong -/

open OMA.S_oeis_a280745

/-- Swapping positive values with identical prime divisors preserves every prime run. -/
private theorem valid_swap {f : ℕ → ℕ} (hf : Valid f) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hs : ∀ q : ℕ, q.Prime → (q ∣ x ↔ q ∣ y)) :
    Valid (fun i => Equiv.swap x y (f i)) := by
  have div_swap (q : ℕ) (hq : q.Prime) (z : ℕ) : q ∣ Equiv.swap x y z ↔ q ∣ z := by
    by_cases hzx : z = x
    · subst z
      simpa using (hs q hq).symm
    by_cases hzy : z = y
    · subst z
      simpa using hs q hq
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases h : f i = x
    · simpa [h] using hy
    by_cases h' : f i = y
    · simpa [h'] using hx
    change 0 < Equiv.swap x y (f i)
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact hf.1 i hi
  · intro i j hi hj hij
    exact hf.2.1 i j hi hj ((Equiv.swap x y).injective hij)
  · intro i hi q hq hd
    simpa only [div_swap q hq] using hf.2.2 i hi q hq ((div_swap q hq _).mp hd)

theorem OMA.solution : OMA.R_oeis_a280745_R1_H2_R1.H1 := by
  intro a ha n y hn hy hs fresh
  by_contra! hlt
  let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < n → f i = a i) ∧ f n = v}
  have he : a n = sInf S := ha n hn
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at he
    omega
  have least := isLeast_csInf hS
  obtain ⟨f, hf, agrees, hfn⟩ := (he.symm ▸ least.1 : a n ∈ S)
  have mem : y ∈ S := by
    refine ⟨_, valid_swap hf (by omega : 0 < a n) hy hs, ?_, ?_⟩
    · intro i hi hin
      have hne : f i ≠ a n := fun heq => (Nat.ne_of_lt hin) (hf.2.1 i n hi hn (heq.trans hfn.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hne (fun h => fresh i hi hin ((agrees i hi hin).symm.trans h))]
      exact agrees i hi hin
    · simp [hfn]
  exact (Nat.not_le_of_lt hlt) (he.symm ▸ least.2 mem)
