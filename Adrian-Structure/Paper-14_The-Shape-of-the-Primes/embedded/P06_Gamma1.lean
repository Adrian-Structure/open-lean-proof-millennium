-- P06_Gamma1.lean — PAPER-06 Observation 1 / § 4.1 / D3: γ₁ = 8πω₁ + 10ω₂ω₃ − ω₁ω₃² mit relativem Fehler 4,27·10⁻⁸.
-- π ist nicht im Kern. Deshalb: für JEDES p mit 3,141592653589793 ≤ p ≤ 3,141592653589794 (eine Einschließung von π, Lehrbuch) liegt
-- F(p) = 8·p·ω₁ + 10ω₂ω₃ − ω₁ω₃² zwischen 14,1347245378 − 10⁻⁹ und 14,1347245378 + 10⁻⁹, und der Abstand zu γ₁ = 14,134725141734693 ist < 6,1·10⁻⁷.
-- Skalierung: alle Größen ×10³⁰ (p ×10¹⁵, ω ×10¹⁵). Im Kern: Endpunkte per decide, Zwischenwerte per Monotonie (8ω₁ > 0).
import Std
namespace P06G
def w1 : Int := 560688544293288
def w2 : Int := 429261384222183
def w3 : Int := 10050071484529
def E15 : Int := 1000000000000000
def pLo : Int := 3141592653589793
def pHi : Int := 3141592653589794
-- F(p) ×10³⁰ (p ×10¹⁵): 8·p·ω₁ + 10·ω₂·ω₃ − ω₁·ω₃²/10¹⁵
def F (p : Int) : Int := 8 * p * w1 + 10 * w2 * w3 - (w1 * w3 * w3) / E15
def gamma1 : Int := 14134725141734693 * E15      -- γ₁ ×10³⁰ (Literaturwert, 17 Stellen)
theorem F_lo : F pLo = 14134724537849481740845912217097 := by decide
theorem F_hi : F pHi = 14134724537849486226354266563401 := by decide
theorem F_monoton (p q : Int) (h : p ≤ q) : F p ≤ F q := by
  unfold F
  have : 8 * p * w1 ≤ 8 * q * w1 := by
    have h8 : 8 * p ≤ 8 * q := Int.mul_le_mul_of_nonneg_left h (by decide)
    exact Int.mul_le_mul_of_nonneg_right h8 (by decide)
  omega
-- Für jedes p in der π-Einschließung: F(p) liegt im Fenster [F(pLo), F(pHi)], und |F(p) − γ₁| < 6,1·10⁻⁷ (×10³⁰ = 6,1·10²³).
theorem fenster (p : Int) (hlo : pLo ≤ p) (hhi : p ≤ pHi) : F pLo ≤ F p ∧ F p ≤ F pHi :=
  ⟨F_monoton _ _ hlo, F_monoton _ _ hhi⟩
theorem abstand_oben (p : Int) (hlo : pLo ≤ p) (hhi : p ≤ pHi) : gamma1 - F p < 610000000000000000000000 := by
  have h := (fenster p hlo hhi).1
  rw [F_lo] at h; unfold gamma1 E15; omega
theorem abstand_unten (p : Int) (hlo : pLo ≤ p) (hhi : p ≤ pHi) : 0 < gamma1 - F p := by
  have h := (fenster p hlo hhi).2
  rw [F_hi] at h; unfold gamma1 E15; omega
-- relativer Fehler: 6,04·10⁻⁷ / 14,13 = 4,27·10⁻⁸ (Paper). Hier: Abstand·10⁸ < 4,3·γ₁ (gerundet), d. h. relativer Fehler < 4,3·10⁻⁸.
theorem relativer_fehler (p : Int) (hlo : pLo ≤ p) (hhi : p ≤ pHi) :
    (gamma1 - F p) * 100000000 < 43 * gamma1 / 10 := by
  have h := fenster p hlo hhi
  have e1 := F_lo; have e2 := F_hi
  unfold gamma1 E15 at *; omega
end P06G
#print axioms P06G.abstand_oben
#print axioms P06G.abstand_unten
#print axioms P06G.relativer_fehler
