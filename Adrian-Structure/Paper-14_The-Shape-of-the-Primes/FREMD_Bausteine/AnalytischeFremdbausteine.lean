import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

/- Quellen und Provenienz, KARIN/ChatGPT, 30.10.2026.
Mathematische Literatur: Bombieri, The Riemann Hypothesis (CMI);
Oswald und Steuding, Aspects of Zeta-Function Theory in the Mathematical
Works of Adolf Hurwitz, DOI 10.1007/978-3-319-28203-9_20.
Die folgenden analytischen Beweise stammen AUS MATHLIB, nicht aus deren
lokalen Std-Kern-Dateien: David Loeffler, RiemannZeta.lean (2023) und
HurwitzZeta.lean (2024), Apache 2.0. Diese Datei verweist explizit auf sie;
sie beansprucht keine neue mathematische Aussage oder Formalisierung.
Nichtverschwinden: Mathlib/NumberTheory/LSeries/Nonvanishing.lean,
Michael Stoll und David Loeffler (2024), Apache 2.0. -/

open Complex HurwitzZeta
open scoped Topology
namespace KARINAnalytischeFremdbelege

theorem vollendete_funktionalgleichung (s : ℂ) :
    completedRiemannZeta (1-s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

theorem regulierte_vollendete_zeta_ganz :
    Differentiable ℂ completedRiemannZeta₀ :=
  differentiable_completedZeta₀

theorem riemann_funktionalgleichung {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1) :
    riemannZeta (1-s) = 2 * (2 * Real.pi) ^ (-s) * Gamma s *
      cos (Real.pi*s/2) * riemannZeta s :=
  riemannZeta_one_sub hs hs1

theorem hurwitz_funktionalgleichung (a : UnitAddCircle) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs1 : a ≠ 0 ∨ s ≠ 1) :
    hurwitzZeta a (1-s) = (2 * Real.pi) ^ (-s) * Gamma s *
      (exp (-Real.pi*I*s/2)*expZeta a s +
       exp (Real.pi*I*s/2)*expZeta (-a) s) :=
  hurwitzZeta_one_sub a hs hs1


/-- Das Residuum am einfachen Pol s=1 ist eins (Grenzwertaussage). -/
theorem residuum_eins :
    Filter.Tendsto (fun s : ℂ => (s-1)*riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  riemannZeta_residue_one

theorem zeta_nichtnull_re_ge_eins {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

#print axioms residuum_eins
#print axioms zeta_nichtnull_re_ge_eins

#print axioms vollendete_funktionalgleichung
#print axioms regulierte_vollendete_zeta_ganz
#print axioms riemann_funktionalgleichung
#print axioms hurwitz_funktionalgleichung
end KARINAnalytischeFremdbelege
