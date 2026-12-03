import Main
import Adrian.RHZeile

/-!
# Adrian-Struktur, unbedingt (23.11.2026)
Die eine Zeile `hRH` aus `Adrian.RHZeile` wird durch Alpöges `riemannHypothesis` ersetzt.
FREMD (Alpöge) und EIGEN (Roberto) nur über `import` verbunden. Nur lokal.
-/

theorem schritt7_u : Schritt7.Schritt7 := RHZeile.schritt7 riemannHypothesis
theorem theorem11_u : Schritt7.Theorem11Ziel' := RHZeile.theorem11 riemannHypothesis
theorem theorem11_fortsetzung_u : Schritt7.Theorem11Fortsetzung := RHZeile.theorem11_fortsetzung riemannHypothesis
theorem nullstellenfrei_u : Schritt7.Nullstellenfrei := RHZeile.nullstellenfrei riemannHypothesis
theorem stehende_welle_u : StehendeWelle.Kernbehauptung := RHZeile.stehende_welle riemannHypothesis
theorem alle_trommeln_plan_u : TrommelHarfe.AlleTrommelnPlan := RHZeile.alle_trommeln_plan riemannHypothesis
theorem alle_terme_plan_u {ρ : ℂ} (hρ : ρ ∈ TrommelHarfe.NichttrivialeNullstellen)
    (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    ‖(x : ℂ) ^ ρ‖ / x ^ (1 / 2 : ℝ) = ‖(y : ℂ) ^ ρ‖ / y ^ (1 / 2 : ℝ) :=
  RHZeile.alle_terme_plan riemannHypothesis hρ x y hx hy

#print axioms schritt7_u
#print axioms theorem11_u
#print axioms theorem11_fortsetzung_u
#print axioms nullstellenfrei_u
#print axioms stehende_welle_u
#print axioms alle_trommeln_plan_u
#print axioms alle_terme_plan_u
