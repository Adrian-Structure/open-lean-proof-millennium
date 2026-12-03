import Std
/-!
MoebiusAllgemein.lean — 23.10.2026, Lean-Kern (import Std, kein Mathlib, kein sorry, kein native_decide).

Die Möbius-Brücke χ(K(x,B)) = 1 − Σ_{n ≤ B, P⁺(n) ≤ x} μ(n) war bisher nur instanzweise (B = 30 … 2000, decide)
geprüft (MoebiusBruecke.lean, MoebiusInstanzen.lean). Hier steht sie ALLGEMEIN als Satz über endliche Listen.

Modell: Ecken = eine beliebige Liste P natürlicher Zahlen. Teilmengen = Unterlisten (`subs`, Bitmasken-Rekursion:
Unterlisten von a :: P = Unterlisten von P ∪ a :: (Unterlisten von P)). Ein Simplex = nichtleere Unterliste S mit
Produkt ≤ B; χ = Σ_S (−1)^(|S|−1). Möbius-Seite: Σ über ALLE Unterlisten S (auch die leere, Produkt 1) mit Produkt ≤ B
von (−1)^|S|.

Satz `chi_eq_eins_minus_moebius`: für jede Liste P und jedes B ≥ 1 gilt chi P B = 1 − moeb P B (Int), per Induktion
über P; beim Anhängen von a kippt das Vorzeichen jedes neuen Terms, und die leere Menge liefert die 1.
Bemerkung: Für diese kombinatorische Aussage wird weder Primalität noch Verschiedenheit der Ecken gebraucht
(Unterlisten werden als Positionsmuster gezählt, nicht als Zahlen). B ≥ 1 ist nötig (bei B = 0 ist beides 0).

Einordnung: Die allgemeine Aussage ist die kombinatorische Hälfte von Björner (2011) („A cell complex in number theory"):
χ des Komplexes = 1 − Σ μ über die Seiten. Die arithmetische Identifikation — quadratfreie Zahlen n ≤ B mit P⁺(n) ≤ x
↔ Teilmengen der Primzahlen ≤ x mit Produkt ≤ B, und μ(n) = (−1)^|S| — läuft über die Eindeutigkeit der
Primfaktorzerlegung. Die ist HIER NICHT allgemein bewiesen, sondern nur instanzweise per decide geprüft:
(x, B) = (30, 30), (100, 100), (500, 1000) gegen die Werte 4, 0, −74 aus MoebiusInstanzen/MoebiusBruecke.

Für die Gegenprobe braucht man eine schnelle Form der Möbius-Seite (2^95 Unterlisten sind nicht zählbar):
`moebF (a :: P) B = moebF P B − moebF P (B / a)` — allgemein bewiesen gleich `moeb`, sofern alle Ecken ≥ 1
(`moeb_eq_moebF`; hier wird die Voraussetzung „Ecken ≥ 2" tatsächlich benutzt, schwächer als ≥ 1).
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

/-! ## Allgemeiner Teil -/

/-- Produkt einer Liste. -/
def prodL : List Nat → Nat
  | [] => 1
  | a :: S => a * prodL S

/-- (−1)^n, strukturell. -/
def sgn : Nat → Int
  | 0 => 1
  | n + 1 => - sgn n

/-- Alle Unterlisten (= Teilmengen als Positionsmuster): erst ohne a, dann mit a. -/
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | a :: P => subs P ++ (subs P).map (fun S => a :: S)

def sumZ : List Int → Int
  | [] => 0
  | x :: xs => x + sumZ xs

/-- Beitrag eines Simplex zu χ: (−1)^(|S|−1), nur für nichtleeres S mit Produkt ≤ B. -/
def chiTerm (B : Nat) : List Nat → Int
  | [] => 0
  | a :: S => if prodL (a :: S) ≤ B then sgn ((a :: S).length - 1) else 0

/-- Beitrag zur Möbius-Seite: (−1)^|S| für jedes S (auch leer) mit Produkt ≤ B. -/
def moebTerm (B : Nat) (S : List Nat) : Int :=
  if prodL S ≤ B then sgn S.length else 0

def chi (P : List Nat) (B : Nat) : Int := sumZ ((subs P).map (chiTerm B))
def moeb (P : List Nat) (B : Nat) : Int := sumZ ((subs P).map (moebTerm B))

theorem sumZ_map_append (g : List Nat → Int) :
    ∀ xs ys : List (List Nat), sumZ ((xs ++ ys).map g) = sumZ (xs.map g) + sumZ (ys.map g)
  | [], ys => by
      show sumZ (ys.map g) = 0 + sumZ (ys.map g)
      rw [Int.zero_add]
  | x :: xs, ys => by
      show g x + sumZ ((xs ++ ys).map g) = (g x + sumZ (xs.map g)) + sumZ (ys.map g)
      rw [sumZ_map_append g xs ys, Int.add_assoc]

/-- Punktweise: ein nichtleerer Simplex trägt zu χ das Negative seines Möbius-Terms bei. -/
theorem chiTerm_cons (B a : Nat) (S : List Nat) : chiTerm B (a :: S) = - moebTerm B (a :: S) := by
  show (if prodL (a :: S) ≤ B then sgn (S.length + 1 - 1) else 0)
     = -(if prodL (a :: S) ≤ B then sgn (S.length + 1) else 0)
  by_cases h : prodL (a :: S) ≤ B
  · rw [ite_eq_left h, ite_eq_left h, Nat.add_sub_cancel]
    show sgn S.length = - - sgn S.length
    rw [Int.neg_neg]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- Vorzeichenkippe auf dem „mit a"-Teil. -/
theorem kipp (a B : Nat) : ∀ L : List (List Nat),
    sumZ ((L.map (fun S => a :: S)).map (chiTerm B)) = - sumZ ((L.map (fun S => a :: S)).map (moebTerm B))
  | [] => rfl
  | S :: L => by
      show chiTerm B (a :: S) + sumZ ((L.map (fun S => a :: S)).map (chiTerm B))
         = -(moebTerm B (a :: S) + sumZ ((L.map (fun S => a :: S)).map (moebTerm B)))
      rw [kipp a B L, chiTerm_cons, Int.neg_add]

/-- HAUPTSATZ (kombinatorische Möbius-Identität): χ = 1 − Möbius-Summe, für jede Liste P und jedes B ≥ 1. -/
theorem chi_eq_eins_minus_moebius : ∀ (P : List Nat) (B : Nat), 1 ≤ B → chi P B = 1 - moeb P B
  | [], B, h => by
      show (0 : Int) + 0 = 1 - ((if 1 ≤ B then sgn 0 else 0) + 0)
      rw [ite_eq_left h]
      rfl
  | a :: P, B, h => by
      have ih : sumZ ((subs P).map (chiTerm B)) = 1 - sumZ ((subs P).map (moebTerm B)) :=
        chi_eq_eins_minus_moebius P B h
      show sumZ ((subs P ++ (subs P).map (fun S => a :: S)).map (chiTerm B))
         = 1 - sumZ ((subs P ++ (subs P).map (fun S => a :: S)).map (moebTerm B))
      rw [sumZ_map_append, sumZ_map_append, kipp, ih]
      omega

/-! ## Schnelle Möbius-Seite (für die decide-Gegenprobe) -/

def moebF : List Nat → Nat → Int
  | [], B => if 1 ≤ B then 1 else 0
  | a :: P, B => if B = 0 then 0 else moebF P B - moebF P (B / a)

def alleMinEins : List Nat → Bool
  | [] => true
  | a :: P => decide (1 ≤ a) && alleMinEins P

theorem moebTerm_cons (a B : Nat) (S : List Nat) (ha : 1 ≤ a) :
    moebTerm B (a :: S) = - moebTerm (B / a) S := by
  show (if a * prodL S ≤ B then sgn (S.length + 1) else 0) = -(if prodL S ≤ B / a then sgn S.length else 0)
  have e : a * prodL S ≤ B ↔ prodL S ≤ B / a := by
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
  by_cases hc : prodL S ≤ B / a
  · rw [ite_eq_left (e.mpr hc), ite_eq_left hc]
    rfl
  · rw [ite_eq_right (fun h' => hc (e.mp h')), ite_eq_right hc]
    rfl

theorem moeb_map (a B : Nat) (ha : 1 ≤ a) : ∀ L : List (List Nat),
    sumZ ((L.map (fun S => a :: S)).map (moebTerm B)) = - sumZ (L.map (moebTerm (B / a)))
  | [] => rfl
  | S :: L => by
      show moebTerm B (a :: S) + sumZ ((L.map (fun S => a :: S)).map (moebTerm B))
         = -(moebTerm (B / a) S + sumZ (L.map (moebTerm (B / a))))
      rw [moeb_map a B ha L, moebTerm_cons a B S ha, Int.neg_add]

/-- Zerlegung der Möbius-Seite beim Anhängen einer Ecke a ≥ 1. -/
theorem moeb_cons (a B : Nat) (P : List Nat) (ha : 1 ≤ a) :
    moeb (a :: P) B = moeb P B - moeb P (B / a) := by
  show sumZ ((subs P ++ (subs P).map (fun S => a :: S)).map (moebTerm B))
     = sumZ ((subs P).map (moebTerm B)) - sumZ ((subs P).map (moebTerm (B / a)))
  rw [sumZ_map_append, moeb_map a B ha, Int.sub_eq_add_neg]

theorem moeb_eq_moebF : ∀ (P : List Nat) (B : Nat), alleMinEins P = true → moeb P B = moebF P B
  | [], B, _ => by
      show (if prodL [] ≤ B then sgn 0 else 0) + 0 = if 1 ≤ B then 1 else 0
      rw [Int.add_zero]
      rfl
  | a :: P, B, h => by
      have h2 : (decide (1 ≤ a) && alleMinEins P) = true := h
      rw [Bool.and_eq_true] at h2
      have ha : 1 ≤ a := of_decide_eq_true h2.1
      have hP : alleMinEins P = true := h2.2
      rw [moeb_cons a B P ha]
      show moeb P B - moeb P (B / a) = if B = 0 then 0 else moebF P B - moebF P (B / a)
      by_cases hB : B = 0
      · rw [ite_eq_left hB, hB, Nat.zero_div, Int.sub_self]
      · rw [ite_eq_right hB, moeb_eq_moebF P B hP, moeb_eq_moebF P (B / a) hP]

/-! ## Arithmetische Seite (nur Instanzen) — Definitionen wie MoebiusBruecke.lean -/

def isPrime (n : Nat) : Bool :=
  n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)

def primesUpTo (x : Nat) : List Nat :=
  (List.range (x + 1)).filter isPrime

def muAux : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 1
    else if n < p * p then -1
    else if n % (p * p) == 0 then 0
    else if n % p == 0 then - muAux fuel (n / p) (p + 1)
    else muAux fuel n (p + 1)

def mu (n : Nat) : Int := muAux 64 n 2

/-- P⁺(n) ≤ x per Probedivision d = 2 … x (Treibstoff: höchstens x Erhöhungen und log n Divisionen). -/
def glattAux : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, n, d, x =>
    if n ≤ 1 then true
    else if x < d then false
    else if n % d == 0 then glattAux fuel (n / d) d x
    else glattAux fuel n (d + 1) x

def glatt (x n : Nat) : Bool := glattAux (x + 64) n 2 x

/-- Mertens-Summe über n ≤ B mit P⁺(n) ≤ x (μ = 0 für nicht quadratfreie n). -/
def mertensX (x B : Nat) : Int :=
  sumZ ((List.range B).map (fun i => if glatt x (i + 1) then mu (i + 1) else 0))

-- χ_voll wie in MoebiusInstanzen (Simplexzählung über Produkte), zum Wertevergleich
def sumTails (g : Nat → List Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: rest => g p rest + sumTails g rest

def simplices : Nat → List Nat → Nat → Nat
  | 0 => fun _ _ => 1
  | k + 1 => fun L M => sumTails (fun p rest => simplices k (rest.filter (fun q => p * q ≤ M)) (M / p)) L

def f (k x M : Nat) : Nat := simplices k (primesUpTo x) M
def chiVoll (x M : Nat) : Int := (f 1 x M : Int) - f 2 x M + f 3 x M - f 4 x M + f 5 x M

/-- Kontrolle der schnellen Form gegen die direkte Unterlistenzählung (2^10 Unterlisten). -/
theorem moeb_30_direkt : moeb (primesUpTo 30) 30 = -3 ∧ moebF (primesUpTo 30) 30 = -3 := by decide +kernel

theorem gegenprobe_30 :
    chi (primesUpTo 30) 30 = 4 ∧ moeb (primesUpTo 30) 30 = mertensX 30 30 ∧ chiVoll 30 30 = chi (primesUpTo 30) 30 := by
  have hm : moeb (primesUpTo 30) 30 = moebF (primesUpTo 30) 30 := moeb_eq_moebF _ _ (by decide +kernel)
  have h1 : moebF (primesUpTo 30) 30 = -3 := by decide +kernel
  have h2 : mertensX 30 30 = -3 := by decide +kernel
  have h3 : chiVoll 30 30 = 4 := by decide +kernel
  have hc : chi (primesUpTo 30) 30 = 4 := by
    rw [chi_eq_eins_minus_moebius _ _ (by decide), hm, h1]
    rfl
  exact ⟨hc, by rw [hm, h1, h2], by rw [h3, hc]⟩

theorem gegenprobe_100 :
    chi (primesUpTo 100) 100 = 0 ∧ moeb (primesUpTo 100) 100 = mertensX 100 100 ∧ chiVoll 100 100 = chi (primesUpTo 100) 100 := by
  have hm : moeb (primesUpTo 100) 100 = moebF (primesUpTo 100) 100 := moeb_eq_moebF _ _ (by decide +kernel)
  have h1 : moebF (primesUpTo 100) 100 = 1 := by decide +kernel
  have h2 : mertensX 100 100 = 1 := by decide +kernel
  have h3 : chiVoll 100 100 = 0 := by decide +kernel
  have hc : chi (primesUpTo 100) 100 = 0 := by
    rw [chi_eq_eins_minus_moebius _ _ (by decide), hm, h1]
    rfl
  exact ⟨hc, by rw [hm, h1, h2], by rw [h3, hc]⟩

theorem gegenprobe_500_1000 :
    chi (primesUpTo 500) 1000 = -74 ∧ moeb (primesUpTo 500) 1000 = mertensX 500 1000
      ∧ chiVoll 500 1000 = chi (primesUpTo 500) 1000 := by
  have hm : moeb (primesUpTo 500) 1000 = moebF (primesUpTo 500) 1000 := moeb_eq_moebF _ _ (by decide +kernel)
  have h1 : moebF (primesUpTo 500) 1000 = 75 := by decide +kernel
  have h2 : mertensX 500 1000 = 75 := by decide +kernel
  have h3 : chiVoll 500 1000 = -74 := by decide +kernel
  have hc : chi (primesUpTo 500) 1000 = -74 := by
    rw [chi_eq_eins_minus_moebius _ _ (by decide), hm, h1]
    rfl
  exact ⟨hc, by rw [hm, h1, h2], by rw [h3, hc]⟩

#print axioms sumZ_map_append
#print axioms chiTerm_cons
#print axioms kipp
#print axioms chi_eq_eins_minus_moebius
#print axioms moebTerm_cons
#print axioms moeb_map
#print axioms moeb_cons
#print axioms moeb_eq_moebF
#print axioms moeb_30_direkt
#print axioms gegenprobe_30
#print axioms gegenprobe_100
#print axioms gegenprobe_500_1000
