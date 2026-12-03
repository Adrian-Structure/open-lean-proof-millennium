-- ZhangLemma6Gegenbeispiel.lean — 15.10.2026, Anna (Vorlage: Anna-Zeta). Lean-Kern.
-- Zhang v62, Lemma 6 behauptet: f(s) = Π (1 + (s−α_i)²/β_i²)^{m_i} symmetrisch, f(s) = f(1−s), 0 < α_i < 1, ⇒ alle α_i = ½.
-- Endliches Gegenbeispiel (Anna-Zeta): F(s) = (1 + (s − 0,3)²)(1 + (s − 0,7)²). F(s) = F(1−s), Nullstellen 0,3 ± i und 0,7 ± i liegen
-- im Streifen 0 < α < 1, jede Vielfachheit 1, Quadrupel (0,3 ± i, 0,7 ± i) — und α₁ = 0,3 ≠ ½.
-- Skaliert mit 10 (alles ganzzahlig): G(t) = (100 + (t − 3)²)(100 + (t − 7)²), Symmetrie t ↦ 10 − t.
import Std
namespace ZL6
def g (a t : Int) : Int := 100 + (t - a)*(t - a)
def G (t : Int) : Int := g 3 t * g 7 t
-- 1. Symmetrie G(t) = G(10 − t) für ALLE t (das ist f(s) = f(1−s) mit s = t/10).
theorem g_spiegel (t : Int) : g 3 (10 - t) = g 7 t ∧ g 7 (10 - t) = g 3 t := by
  unfold g; constructor
  · have : (10 - t - 3) = -(t - 7) := by omega
    rw [this, Int.neg_mul_neg]
  · have : (10 - t - 7) = -(t - 3) := by omega
    rw [this, Int.neg_mul_neg]
theorem G_symmetrisch (t : Int) : G (10 - t) = G t := by
  unfold G; rw [(g_spiegel t).1, (g_spiegel t).2, Int.mul_comm]
-- 2. Die beiden Faktoren sind verschieden (keine Vielfachheit > 1): g 3 ≠ g 7 als Funktionen, z.B. bei t = 3.
theorem faktoren_verschieden : g 3 3 ≠ g 7 3 := by decide
-- 3. Die Faktoren sind irreduzibel über ℝ (Diskriminante < 0): g a t = 100 + (t−a)² > 0 für alle t — keine reelle Nullstelle.
theorem g_positiv (a t : Int) : 0 < g a t := by
  unfold g
  have h : 0 ≤ (t - a)*(t - a) := by
    rcases Int.le_total 0 (t - a) with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(t - a) := Int.neg_nonneg_of_nonpos h
      have := Int.mul_nonneg h' h'; rwa [Int.neg_mul_neg] at this
  omega
-- 4. Und α₁ = 3/10 ≠ ½: 2·3 ≠ 10. Zhangs Schluss „f(s) = f(1−s) ⇒ α_i = ½" gilt also nicht als Allaussage über symmetrische Produkte dieser Form.
theorem alpha_nicht_halb : (2 * 3 : Int) ≠ 10 := by decide
-- 5. Die Zahlen des Beispiels: G(0) = G(10), G(3) = G(7), und der Kreuzfall von Zhangs Gl. (19c): α_i + α_l = 1 (3 + 7 = 10), β_i² = β_l² (100 = 100).
theorem beispielwerte : G 0 = G 10 ∧ G 3 = G 7 ∧ G 5 = 104 * 104 ∧ (3 + 7 : Int) = 10 := by decide
end ZL6
#print axioms ZL6.G_symmetrisch
#print axioms ZL6.g_positiv
#print axioms ZL6.faktoren_verschieden
#print axioms ZL6.beispielwerte
