import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Anna, 24.10.2026 — ✱91 als ζ(2s)/ζ(s), mit Mathlib [M].
Für Re s > 1:  Σ λ(n) n^(−s) = ζ(2s) / ζ(s).
Selbstständig (die Hilfssätze aus ANNA_Potenzspur91_Allgemein und ANNA_Potenzspur91_Reihe sind hier
wiederholt, damit die Datei allein kompiliert). Nicht bewiesen: die Fortsetzung in 0 < Re s < 1. -/

open ArithmeticFunction LSeries Finset
set_option autoImplicit false
namespace AdrianZeta2s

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

noncomputable abbrev lamC : ArithmeticFunction ℂ := ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)
noncomputable abbrev zetaC : ArithmeticFunction ℂ := ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

theorem QC_apply (n : ℕ) : (lamC * zetaC) n = ((Qz n : ℤ) : ℂ) := by
  rw [coe_mul_zeta_apply, Qz, coe_mul_zeta_apply]
  push_cast
  simp [lamC, intCoe_apply]

theorem term_QC_sq (s : ℂ) (k : ℕ) :
    term (fun n => (lamC * zetaC) n) s (k ^ 2) = term 1 (2 * s) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk0 : k ≠ 0 := hk.ne'
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  rw [term_of_ne_zero hk2, term_of_ne_zero hk0, QC_apply, Qz_square _ hk2,
    if_pos ⟨k, by ring⟩]
  have hc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have : ((k ^ 2 : ℕ) : ℂ) ^ s = (k : ℂ) ^ (2 * s) := by
    rw [show (k ^ 2 : ℕ) = k * k by ring, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      show 2 * s = s + s by ring, Complex.cpow_add _ _ hc]
  rw [this]
  simp

/-- Die Quadratreihe ist ζ(2s). -/
theorem L_Q_eq {s : ℂ} (hs : 1 < (2 * s).re) :
    LSeries (fun n => (lamC * zetaC) n) s = riemannZeta (2 * s) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  unfold LSeries
  have hinj : Function.Injective (fun k : ℕ => k ^ 2) := Nat.pow_left_injective two_ne_zero
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun k => term_QC_sq s k
  · intro n hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (term_zero _ _)
    rw [Function.mem_support, term_of_ne_zero hn0, QC_apply, Qz_square _ hn0] at hn
    by_cases hs2 : IsSquare n
    · obtain ⟨r, hr⟩ := hs2
      exact ⟨r, by simp [hr, sq]⟩
    · exact absurd (by rw [if_neg hs2]; simp) hn

theorem lam_summierbar {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => lamC n) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
  simp only [lamC, intCoe_apply, liouville_apply hn]; push_cast; simp

theorem zetaC_eq : (fun n => zetaC n) = (fun n => ((zeta n : ℕ) : ℂ)) := by
  funext n; simp [zetaC, natCoe_apply]

/-- Hauptsatz: Σ λ(n) n^(−s) = ζ(2s)/ζ(s) für Re s > 1. -/
theorem liouville_reihe {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => lamC n) s = riemannZeta (2 * s) / riemannZeta s := by
  have h2 : 1 < (2 * s).re := by simp; linarith
  have hz : LSeriesSummable (fun n => zetaC n) s := by rw [zetaC_eq]; exact LSeriesSummable_zeta_iff.mpr hs
  have hm := LSeries_mul' (lam_summierbar hs) hz
  rw [zetaC_eq, LSeries_zeta_eq_riemannZeta hs] at hm
  rw [← L_Q_eq h2, hm, mul_div_cancel_right₀ _ (riemannZeta_ne_zero_of_one_le_re hs.le)]

#print axioms L_Q_eq
#print axioms liouville_reihe
end AdrianZeta2s
