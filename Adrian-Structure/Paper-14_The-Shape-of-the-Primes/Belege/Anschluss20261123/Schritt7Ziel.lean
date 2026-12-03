/-
Schritt7Ziel.lean — Mathlib (Lean 4.35.0-rc4, Projekt ~/work/adrian-lean). Hephaistos, 31.10.2026.
Zweck: den fehlenden Schritt 7 der Beweiskette (Loop 1, 31.10.) als exakte Lean-Aussage festnageln und
die drei Brücken des Fable-Beraters (C4, C5, C6) sowie das Quadrupel (C2) beweisen. Hier wird RH NICHT bewiesen;
`Schritt7` ist eine Definition (Prop), kein Satz. Bewiesen werden nur Äquivalenzen und Lehrbuchbrücken (Klasse S).
-/
import Mathlib

open Complex

namespace Schritt7

/-! ## C5 — Produkt-Seite: der Liouville-Flip λ(p·n) = −λ(n) (PAPER-14 § 3.12) -/
theorem liouville_prime_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ArithmeticFunction.liouville (p * n) = - ArithmeticFunction.liouville n := by
  rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  simp

/-! ## C4 — die Linie σ = ½ als Konvergenzrand der Primzahlsumme Σ p^{−2σ} -/
theorem primes_summable_iff (σ : ℝ) :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-(2 * σ))) ↔ 1 / 2 < σ := by
  rw [Nat.Primes.summable_rpow]
  constructor <;> intro h <;> linarith

/-! ## C6 — Theta-Seite: die Modularität θ(−1/τ) = (−iτ)^{1/2} θ(τ) (Mathlib, nur neu benannt) -/
theorem theta_inversion (τ : UpperHalfPlane) :
    jacobiTheta ↑(ModularGroup.S • τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ :=
  jacobiTheta_S_smul τ

/-! ## C2 — das Quadrupel: aus ζ(ρ) = 0 im Streifen folgt ζ(1−ρ) = 0 (Funktionalgleichung) -/
theorem zeta_zero_one_sub {ρ : ℂ} (h0 : riemannZeta ρ = 0) (h1 : 0 < ρ.re) (h2 : ρ.re < 1) :
    riemannZeta (1 - ρ) = 0 := by
  have hs : ∀ n : ℕ, ρ ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    linarith
  have hs' : ρ ≠ 1 := by
    intro hn
    rw [hn] at h2
    simp at h2
  rw [riemannZeta_one_sub hs hs', h0, mul_zero]

/-! ## Schritt 7 selbst: „ρ bildet mit 1−ρ̄ ein Paar", und was das algebraisch heißt -/

/-- Konjugiertes Paar im Sinn von StehendeWelle.kreis: ρ̄ = 1 − ρ. Das ist genau Re ρ = ½. (Klasse S, Algebra.) -/
theorem paar_iff_linie (ρ : ℂ) : (starRingEnd ℂ) ρ = 1 - ρ ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext
    · simp [h]; linarith
    · simp

/-- **Schritt 7** (Loop 1, 31.10.2026): jede Nullstelle im kritischen Streifen bildet mit 1−ρ̄ ein Paar.
Eine DEFINITION, kein Satz. Niemand hat sie bewiesen. -/
def Schritt7 : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → (starRingEnd ℂ) ρ = 1 - ρ

/-- Schritt 7 ist wörtlich die Riemannsche Vermutung im Streifen. -/
theorem schritt7_iff_streifen :
    Schritt7 ↔ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  unfold Schritt7
  constructor <;> intro h ρ h0 h1 h2 <;> have := h ρ h0 h1 h2
  · exact (paar_iff_linie ρ).mp this
  · exact (paar_iff_linie ρ).mpr this

/-- Aus Mathlibs `RiemannHypothesis` folgt Schritt 7. -/
theorem rh_imp_schritt7 (h : RiemannHypothesis) : Schritt7 := by
  intro ρ h0 h1 h2
  rw [paar_iff_linie]
  apply h ρ h0
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith
  · intro hn
    rw [hn] at h2
    simp at h2

/-! ## Theorem 11 des Papers als Ziel (Definition, kein Satz): F(s) = ζ(2s)/ζ(s) holomorph auf Re s > ½
KORREKTUR 31.10. (Hinweis KARIN): Mathlibs `riemannZeta 1` ist ein zugewiesener Wert, kein Pol. Der punktweise Quotient F
hat bei s = 1 den Wert ζ(2)/riemannZeta 1 ≠ 0, die holomorphe Fortsetzung hätte F(1) = 0. `Theorem11Ziel` (volle Halbebene,
punktweises F) ist deshalb FALSCH formuliert und wird nicht benutzt; die brauchbare Fassung ist `Theorem11Ziel'` auf der
punktierten Halbebene {Re s > ½} \ {1}. Die hebbare Singularität bei 1 ist ein getrennter Satz (Theorem11.lean). -/
noncomputable def F (s : ℂ) : ℂ := riemannZeta (2 * s) / riemannZeta s
/-- VERALTET, siehe Korrektur oben: bei s = 1 unstetig, daher in keine Richtung beweisbar. -/
def Theorem11Ziel : Prop := DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re}
/-- Theorem 11, punktierte Fassung: F holomorph auf der Halbebene ohne s = 1. -/
def Theorem11Ziel' : Prop := DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re} \ {1})

end Schritt7

#print axioms Schritt7.liouville_prime_mul
#print axioms Schritt7.primes_summable_iff
#print axioms Schritt7.theta_inversion
#print axioms Schritt7.zeta_zero_one_sub
#print axioms Schritt7.paar_iff_linie
#print axioms Schritt7.schritt7_iff_streifen
#print axioms Schritt7.rh_imp_schritt7
