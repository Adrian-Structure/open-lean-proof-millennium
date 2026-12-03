import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Anna, 24.10.2026 — die ✱91-Zählung als Dirichlet-Reihe, mit Mathlib [M].
Für Re s > 1:  L(λ, s) · ζ(s) = L(Q, s),  also  L(λ, s) = L(Q, s) / ζ(s),
wobei Q = λ ⋆ 1 der Quadrat-Anzeiger ist (ANNA_Potenzspur91_Allgemein). Klassisch ist L(Q, s) = ζ(2s);
diese Umindizierung ist hier NICHT bewiesen. Die Fortsetzung in den kritischen Streifen ebenfalls nicht. -/

open ArithmeticFunction LSeries
set_option autoImplicit false
namespace AdrianReihe

noncomputable abbrev lamC : ArithmeticFunction ℂ := ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)
noncomputable abbrev zetaC : ArithmeticFunction ℂ := ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

theorem lam_beschraenkt (n : ℕ) (hn : n ≠ 0) : ‖(lamC n)‖ ≤ 1 := by
  simp only [lamC, intCoe_apply, liouville_apply hn]
  push_cast
  simp

theorem lam_summierbar {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => lamC n) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => lam_beschraenkt n hn) hs

theorem zetaC_eq : (fun n => zetaC n) = (fun n => ((zeta n : ℕ) : ℂ)) := by
  funext n; simp [zetaC, natCoe_apply]

theorem zeta_summierbar {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => zetaC n) s := by
  rw [zetaC_eq]; exact LSeriesSummable_zeta_iff.mpr hs

theorem L_zetaC {s : ℂ} (hs : 1 < s.re) : LSeries (fun n => zetaC n) s = riemannZeta s := by
  rw [zetaC_eq]; exact LSeries_zeta_eq_riemannZeta hs

/-- L(λ, s) · ζ(s) = L(λ ⋆ 1, s) für Re s > 1. -/
theorem reihe_mal_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => lamC n) s * riemannZeta s = LSeries (fun n => (lamC * zetaC) n) s := by
  rw [LSeries_mul' (lam_summierbar hs) (zeta_summierbar hs), L_zetaC hs]

/-- L(λ, s) = L(Q, s) / ζ(s) für Re s > 1. -/
theorem reihe_ist_quotient {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => lamC n) s = LSeries (fun n => (lamC * zetaC) n) s / riemannZeta s := by
  have h0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [← reihe_mal_zeta hs, mul_div_cancel_right₀ _ h0]

#print axioms reihe_mal_zeta
#print axioms reihe_ist_quotient
end AdrianReihe
