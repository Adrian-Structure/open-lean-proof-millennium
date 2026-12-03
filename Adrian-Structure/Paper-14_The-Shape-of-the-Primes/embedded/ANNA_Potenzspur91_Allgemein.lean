import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Anna, 24.10.2026 — ✱91 allgemein, mit Mathlib [M].
Robertos Lesart (Befund 17.10.2026, Principia91.lean): ✱91 führt den Schrittindex, λ(n) = (−1)^Ω(n);
jede Primzahl ist ein Flip, jedes Quadrat eine Rückkehr. Hier für ALLE n (bisher nur n ≤ 2000):
  Σ_{d ∣ n} λ(d) = 1, wenn jeder Exponent von n gerade ist (n ist ein Quadrat), sonst 0. -/

open ArithmeticFunction Finset
set_option autoImplicit false
namespace AdrianPotenzspur

theorem wechselsumme (k : ℕ) :
    ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ i) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with hk | hk
    · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (Even.add_one hk)
      rw [if_pos hk, if_neg this, Odd.neg_one_pow (Even.add_one hk)]; norm_num
    · have : Even (k + 1) := Odd.add_one hk
      have hn : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      rw [if_neg hn, if_pos this, Even.neg_one_pow this]; norm_num

theorem liouville_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    liouville (p ^ i) = (-1 : ℤ) ^ i := by
  rw [liouville_apply (pow_ne_zero i hp.ne_zero), cardFactors_apply_prime_pow hp]

/-- Auf einer Primpotenz: Rückkehr genau bei geradem Exponenten. -/
theorem potenzspur_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (liouville * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) (p ^ k) = if Even k then 1 else 0 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [liouville_prime_pow hp]
  exact wechselsumme k

theorem multiplikativ : (liouville * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)).IsMultiplicative :=
  isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

/-- Hauptsatz ✱91: Σ_{d∣n} λ(d) = Π_{p ∣ n} [Exponent von p gerade]. -/
theorem potenzspur (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d =
      ∏ p ∈ n.primeFactors, (if Even (n.factorization p) then (1 : ℤ) else 0) := by
  rw [← coe_mul_zeta_apply, multiplikativ.multiplicative_factorization _ hn, Nat.prod_factorization_eq_prod_primeFactors]
  exact prod_congr rfl fun p hp => potenzspur_prime_pow (Nat.prime_of_mem_primeFactors hp) _

/-- Alle Exponenten gerade (n Quadrat) ⇒ Summe 1. -/
theorem rueckkehr (n : ℕ) (hn : n ≠ 0) (h : ∀ p, Even (n.factorization p)) :
    ∑ d ∈ n.divisors, liouville d = 1 := by
  rw [potenzspur n hn]
  exact prod_eq_one fun p _ => by rw [if_pos (h p)]

/-- Ein ungerader Exponent ⇒ Summe 0. -/
theorem flip_loescht (n : ℕ) (hn : n ≠ 0) (p : ℕ) (hp : p.Prime) (hpn : p ∣ n)
    (hodd : ¬ Even (n.factorization p)) : ∑ d ∈ n.divisors, liouville d = 0 := by
  rw [potenzspur n hn]
  exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩) (by rw [if_neg hodd])

#print axioms potenzspur
#print axioms rueckkehr
#print axioms flip_loescht
end AdrianPotenzspur
