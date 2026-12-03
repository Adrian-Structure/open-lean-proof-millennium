/- Provenienz: Anna, 24.10.2026, ANNA_Skalenidentitaet.lean und
ANNA_Potenzspur91_Zeta2s.lean liefern Faltung und Quadrat-Anzeiger.
KARIN/ChatGPT, 30.10.2026: explizite endliche Umindizierung n=k^2,
Satz AdrianSkalen.quadratfaltung. Selbststaendige Datei, keine lokalen Imports.
Keine neue mathematische Prioritaet beansprucht. -/
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Anna, 24.10.2026 — Skalen-Identität für ALLE B, mit Mathlib [M].
Bisher (MoebiusPotenzspur.lean) nur für B ≤ 2000 per decide. Mit Q := λ ⋆ 1 (Quadrat-Anzeiger,
ANNA_Potenzspur91_Allgemein.potenzspur) gilt λ = Q ⋆ μ und damit
  L(B) = Σ_{n ≤ B} λ(n) = Σ_{n ≤ B} Q(n) · M(⌊B/n⌋),
d. h. L(B) = Σ_{k² ≤ B} M(⌊B/k²⌋): die Quadrate sind die Rückkehrer, jede trägt eine Mertens-Summe. -/

open ArithmeticFunction Finset
set_option autoImplicit false
namespace AdrianSkalen

/-- Q = λ ⋆ ζ, der ✱91-Quadratanzeiger. -/
noncomputable abbrev Q : ArithmeticFunction ℤ :=
  liouville * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)

theorem liouville_eq_Q_mul_moebius :
    liouville = Q * (moebius : ArithmeticFunction ℤ) := by
  rw [Q, mul_assoc, coe_zeta_mul_moebius, mul_one]

/-- Skalen-Identität, allgemein: L(B) = Σ_{n ≤ B} Q(n) · M(⌊B/n⌋). -/
theorem skalen (B : ℕ) :
    ∑ n ∈ Ioc 0 B, liouville n =
      ∑ n ∈ Ioc 0 B, Q n * ∑ m ∈ Ioc 0 (B / n), (moebius : ArithmeticFunction ℤ) m := by
  conv_lhs => rw [liouville_eq_Q_mul_moebius]
  exact sum_Ioc_mul_eq_sum_sum _ _ B


-- Quadrat-Anzeiger-Beweis aus Anna, ANNA_Potenzspur91_Zeta2s (24.10.2026).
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

noncomputable abbrev Qz : ArithmeticFunction ℤ :=
  liouville * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)

theorem Qz_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : Qz (p ^ k) = if Even k then 1 else 0 := by
  rw [Qz, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  exact wechselsumme k

theorem Qz_mult : Qz.IsMultiplicative := isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

theorem Qz_eq (n : ℕ) (hn : n ≠ 0) :
    Qz n = ∏ p ∈ n.primeFactors, (if Even (n.factorization p) then (1 : ℤ) else 0) := by
  rw [Qz_mult.multiplicative_factorization _ hn, Nat.prod_factorization_eq_prod_primeFactors]
  exact prod_congr rfl fun p hp => Qz_prime_pow (Nat.prime_of_mem_primeFactors hp) _

/-- Q ist der Quadrat-Anzeiger. -/
theorem Qz_square (n : ℕ) (hn : n ≠ 0) : Qz n = if IsSquare n then 1 else 0 := by
  rw [Qz_eq n hn]
  by_cases hs : IsSquare n
  · rw [if_pos hs]
    have he := Nat.isSquare_iff_even_factorization.mp hs
    exact prod_eq_one fun p hp => by rw [if_pos (he p (Nat.prime_of_mem_primeFactors hp))]
  · rw [if_neg hs]
    have : ¬ ∀ p : ℕ, p.Prime → Even (n.factorization p) := fun h => hs (Nat.isSquare_iff_even_factorization.mpr h)
    push_neg at this
    obtain ⟨p, hp, hodd⟩ := this
    have hpos : 0 < n.factorization p := by
      rcases Nat.eq_zero_or_pos (n.factorization p) with h | h
      · exact absurd (h ▸ (⟨0, rfl⟩ : Even 0)) hodd
      · exact h
    have hmem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos hpos.ne', hn⟩
    exact prod_eq_zero hmem (by rw [if_neg hodd])


/-- Explizite Quadratfaltung fuer jedes B, einschliesslich B=0.
    Die vorhandene Faltung wird ueber die injektive Abbildung k -> k^2 umindiziert. -/
theorem quadratfaltung (B : ℕ) :
    ∑ n ∈ Ioc 0 B, liouville n =
      ∑ k ∈ (Ioc 0 B).filter (fun k => k^2 ≤ B),
        ∑ m ∈ Ioc 0 (B / k^2), (moebius : ArithmeticFunction ℤ) m := by
  classical
  rw [skalen]
  have hQ : ∀ n ∈ Ioc 0 B,
      Q n * ∑ m ∈ Ioc 0 (B/n), (moebius : ArithmeticFunction ℤ) m =
      if IsSquare n then ∑ m ∈ Ioc 0 (B/n), (moebius : ArithmeticFunction ℤ) m else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := ne_of_gt (mem_Ioc.mp hn).1
    change Qz n * _ = _
    rw [Qz_square n hn0]
    split <;> simp_all
  rw [sum_congr rfl hQ, ← sum_filter]
  symm
  apply sum_bij (fun k _ => k^2)
  · intro k hk
    obtain ⟨hkI,hkB⟩ := mem_filter.mp hk
    have hkpos := (mem_Ioc.mp hkI).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hkpos 2,hkB⟩, ⟨k, by simp [pow_two]⟩⟩
  · intro a ha b hb hab
    exact Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) hab
  · intro n hn
    obtain ⟨hnI, hnSq⟩ := mem_filter.mp hn
    obtain ⟨k,hk⟩ := hnSq
    have hkn : k^2 = n := by simpa [pow_two] using hk.symm
    have hkpos : 0 < k := by
      by_contra h
      have : k = 0 := by omega
      simp [this] at hkn
      have := (mem_Ioc.mp hnI).1
      omega
    have hkB : k^2 ≤ B := by rw [hkn]; exact (mem_Ioc.mp hnI).2
    refine ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hkpos, ?_⟩, hkB⟩, hkn⟩
    exact le_trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k) hkB
  · intro k hk
    rfl

#print axioms liouville_eq_Q_mul_moebius
#print axioms skalen
#print axioms Qz_square
#print axioms quadratfaltung
end AdrianSkalen
