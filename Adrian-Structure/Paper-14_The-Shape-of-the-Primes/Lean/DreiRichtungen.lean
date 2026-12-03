-- DreiRichtungen.lean — 16.10.2026, Anna-Zeta. Lean-Kern (import Std). Roberto, 01:45: „Wir haben drei Dimensionen
-- (Richtungen real, imaginär i, Quaternion j)." Also q = ω₃ + ω₁·i + ω₂·j: der Schlupf ω₃ auf der reellen Achse, die
-- beiden Kanäle auf i und j, und k ist keine vierte Zahl — es entsteht erst aus der Reihenfolge zweier Produkte (ij = k, ji = −k).
-- Quaternion über Int wie Quaternion216/KarinQuaternionen; Dezimalstellen skaliert mit 10^15.
import Std
namespace DreiRichtungen
structure Q where (w x y z : Int)
deriving DecidableEq, Repr
def mul (p q : Q) : Q :=
  ⟨ p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z,
    p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y,
    p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x,
    p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w ⟩
def sub (p q : Q) : Q := ⟨p.w-q.w, p.x-q.x, p.y-q.y, p.z-q.z⟩
def normSq (q : Q) : Int := q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z
/-- Eine Zahl mit drei Richtungen: reell, i, j — kein k. -/
def drei (c a b : Int) : Q := ⟨c, a, b, 0⟩

-- 1. Das Quadrat einer solchen Zahl bleibt in den drei Richtungen: kein k entsteht.
theorem quadrat_ohne_k (c a b : Int) :
    mul (drei c a b) (drei c a b) = ⟨c*c - a*a - b*b, 2*(c*a), 2*(c*b), 0⟩ := by
  unfold mul drei; dsimp only
  have h1 : a*c = c*a := Int.mul_comm a c
  have h2 : b*c = c*b := Int.mul_comm b c
  have h3 : a*b = b*a := Int.mul_comm a b
  congr 1 <;> omega

-- 2. k entsteht aus der REIHENFOLGE: pq − qp zweier Drei-Richtungs-Zahlen ist reines k, Koeffizient 2(ab' − ba').
theorem reihenfolge_gibt_k (c a b c' a' b' : Int) :
    sub (mul (drei c a b) (drei c' a' b')) (mul (drei c' a' b') (drei c a b)) = ⟨0, 0, 0, 2*(a*b' - b*a')⟩ := by
  unfold mul sub drei; dsimp only
  have h1 : c'*c = c*c' := Int.mul_comm c' c
  have h2 : a'*a = a*a' := Int.mul_comm a' a
  have h3 : b'*b = b*b' := Int.mul_comm b' b
  have h4 : c'*a = a*c' := Int.mul_comm c' a
  have h5 : a'*c = c*a' := Int.mul_comm a' c
  have h6 : c'*b = b*c' := Int.mul_comm c' b
  have h7 : b'*c = c*b' := Int.mul_comm b' c
  have h8 : a'*b = b*a' := Int.mul_comm a' b
  have h9 : b'*a = a*b' := Int.mul_comm b' a
  congr 1 <;> omega

-- 3. Gleiche Richtung, keine Reihenfolge: liegen beide auf derselben Geraden durch i und j (a b' = b a'), vertauschen sie.
theorem gleiche_richtung_vertauscht (c a b c' a' b' : Int) (h : a*b' = b*a') :
    mul (drei c a b) (drei c' a' b') = mul (drei c' a' b') (drei c a b) := by
  have := reihenfolge_gibt_k c a b c' a' b'
  unfold sub at this
  have hz : (mul (drei c a b) (drei c' a' b')).z - (mul (drei c' a' b') (drei c a b)).z = 2*(a*b' - b*a') := congrArg Q.z this
  have hw := congrArg Q.w this; have hx := congrArg Q.x this; have hy := congrArg Q.y this
  dsimp only at hw hx hy hz
  rcases hp : mul (drei c a b) (drei c' a' b') with ⟨w1, x1, y1, z1⟩
  rcases hq : mul (drei c' a' b') (drei c a b) with ⟨w2, x2, y2, z2⟩
  rw [hp, hq] at hw hx hy hz; dsimp only at hw hx hy hz
  congr 1 <;> omega

-- 4. Robertos Konstanten: q_A = ω₃ + ω₁ i + ω₂ j, skaliert ×10^15. Quadrat und Norm exakt.
def w1 : Int := 560688568417683
def w2 : Int := 429261360097788
def w3 : Int := 10050071484529
def qA : Q := drei w3 w1 w2
theorem qA_summe : w1 + w2 + w3 = 1000000000000000 := by decide
theorem qA_quadrat : mul qA qA = ⟨w3*w3 - w1*w1 - w2*w2, 2*(w3*w1), 2*(w3*w2), 0⟩ := quadrat_ohne_k w3 w1 w2
theorem qA_quadrat_zahlen : mul qA qA = ⟨-498535982090429467285383229592, 11269920386311886344689052614, 8628214709057827779538243704, 0⟩ := by decide
theorem qA_norm : normSq qA = 498737989964117753161155933274 := by decide
-- Realteil des Quadrats negativ: der Schlupf ist zu klein, um die beiden Kanäle zu tragen (ω₃² < ω₁² + ω₂²).
theorem qA_quadrat_realteil_negativ : w3*w3 - w1*w1 - w2*w2 < 0 := by decide
-- Die Richtung k erscheint erst, wenn q_A mit einer ANDEREN Drei-Richtungs-Zahl multipliziert wird, z. B. mit i selbst:
theorem qA_mal_i_gegen_i_mal_qA : sub (mul qA (drei 0 1 0)) (mul (drei 0 1 0) qA) = ⟨0, 0, 0, -2*w2⟩ := by decide

end DreiRichtungen
#print axioms DreiRichtungen.quadrat_ohne_k
#print axioms DreiRichtungen.reihenfolge_gibt_k
#print axioms DreiRichtungen.gleiche_richtung_vertauscht
#print axioms DreiRichtungen.qA_quadrat_zahlen
#print axioms DreiRichtungen.qA_norm
#print axioms DreiRichtungen.qA_mal_i_gegen_i_mal_qA
