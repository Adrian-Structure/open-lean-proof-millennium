import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Anna, 24.10.2026 — [M]. In der ✱91-Reihe ζ(2s)/ζ(s) kann der Zähler eine Nullstelle des Nenners
nie wegheben, sobald Re s ≥ ½: dann ist Re 2s ≥ 1 und ζ(2s) ≠ 0. Jede Nullstelle ρ von ζ mit Re ρ ≥ ½
bleibt also eine echte Singularität der ✱91-Zählung (nach meromorpher Fortsetzung; die Fortsetzung der
Reihe selbst ist hier nicht bewiesen). Wegen ρ ↦ 1 − ρ̄ hat jede Nullstelle einen Partner mit Re ≥ ½. -/

theorem zaehler_ne_zero (ρ : ℂ) (h : 1 / 2 ≤ ρ.re) : riemannZeta (2 * ρ) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  simp; linarith

#print axioms zaehler_ne_zero
