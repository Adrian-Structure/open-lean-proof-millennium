-- SigmaS.lean — 15.10.2026, Anna. Lean-Kern. S(σ) = 4σ(1−σ) ≤ 1 mit Gleichheit genau bei σ = ½ (Skill konstante-w3, „nächster Schritt").
-- Skaliert: σ = p/q, q ≠ 0: 4p(q−p) ≤ q², Gleichheit ⇔ 2p = q. Beweis: q² − 4p(q−p) = (q−2p)².
import Std
namespace SigmaS
theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have := Int.mul_nonneg h' h'; rwa [Int.neg_mul_neg] at this
theorem identitaet (p q : Int) : q*q - 4*(p*(q - p)) = (q - 2*p)*(q - 2*p) := by
  have e1 : p*(q - p) = p*q - p*p := Int.mul_sub p q p
  have e2 : (q - 2*p)*(q - 2*p) = q*(q - 2*p) - (2*p)*(q - 2*p) := Int.sub_mul q (2*p) (q - 2*p)
  have e3 : q*(q - 2*p) = q*q - q*(2*p) := Int.mul_sub q q (2*p)
  have e4 : (2*p)*(q - 2*p) = (2*p)*q - (2*p)*(2*p) := Int.mul_sub (2*p) q (2*p)
  have e5 : q*(2*p) = 2*(p*q) := by rw [Int.mul_left_comm, Int.mul_comm q p]
  have e6 : (2*p)*q = 2*(p*q) := Int.mul_assoc 2 p q
  have e7 : (2*p)*(2*p) = 4*(p*p) := by
    rw [Int.mul_assoc, Int.mul_left_comm p 2 p, ← Int.mul_assoc]; rfl
  omega
theorem S_le_one (p q : Int) : 4*(p*(q - p)) ≤ q*q := by
  have h := sq_nonneg (q - 2*p); rw [← identitaet] at h; omega
theorem S_eq_one_iff (p q : Int) : 4*(p*(q - p)) = q*q ↔ 2*p = q := by
  constructor
  · intro h
    have h2 : (q - 2*p)*(q - 2*p) = 0 := by rw [← identitaet]; omega
    rcases Int.mul_eq_zero.mp h2 with h3 | h3 <;> omega
  · intro h
    have h2 : (q - 2*p)*(q - 2*p) = 0 := by rw [show q - 2*p = 0 by omega]; rfl
    have := identitaet p q; omega
end SigmaS
#print axioms SigmaS.S_le_one
#print axioms SigmaS.S_eq_one_iff
