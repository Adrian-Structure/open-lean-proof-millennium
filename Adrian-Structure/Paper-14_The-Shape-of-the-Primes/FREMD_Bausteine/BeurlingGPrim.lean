/-
  BeurlingGPrim.lean
  ------------------
  Kernformalisierung zu: Titus W. Hilberdink, Michel L. Lapidus,
  "Beurling Zeta Functions, Generalised Primes, and Fractal Membranes",
  arXiv:math/0410270v1, 11.10.2004, 31 Seiten.

  Herkunft: FREMD (gruener Bestand). Gesichtet 2026-10-24.
  Abnahme: OFFEN — nur Roberto traegt sie ein.

  Hausregeln dieser Datei:
    nur `import Std`; kein Mathlib; kein ℝ, kein ℂ, kein Float, kein Rat;
    kein `sorry`, kein `native_decide`, kein `grind`, kein eigenes `axiom`.
    Ziel je Satz: #print axioms ≤ [propext, Quot.sound], Classical.choice = 0.

  Was hier formalisiert wird:
    Das Paper ist ganz analytisch (Dirichletreihen, Mellintransformation,
    Kontourintegrale). Formalisierbar im Kern ist das darunterliegende
    ARITHMETISCHE Gebaeude: die g-Primsysteme selbst, ihre g-Ganzzahlen als
    endliche Listen, die Zaehlfunktionen pi_P und N_P, die Ordnungsaxiome
    A1/A2/A3 aus §4, der Potenzvergleich aus Theorem 4.1 und die
    kreuzmultiplizierte Ungleichungskette (4.4) aus Lemma 4.2.
    Dazu endliche Instanzen der Beispiele aus §2.3.

  Abschnitt "GRENZEN DIESER DATEI" steht am Dateiende.
-/

import Std

set_option maxRecDepth 4000000

namespace BeurlingGPrim

/- ========================================================================
   TEIL 0 — Werkzeug im Kern
   ======================================================================== -/

/-- Probedivision mit Brennstoff-Zaehler, Abbruch bei d*d > n. -/
def isPrimeAux (n d fuel : Nat) : Bool :=
  match fuel with
  | 0      => true
  | fuel+1 =>
      if n < d*d then true
      else if n % d == 0 then false
      else isPrimeAux n (d+1) fuel

/-- Primzahltest im Kern. -/
def isPrimeK (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n 2 (n+1)

/-- Die echten Primzahlen bis x, als Liste. -/
def primesUpTo (x : Nat) : List Nat :=
  (List.range (x+1)).filter (fun n => isPrimeK n)

/-- Einfuegen in eine sortierte Liste. -/
def ins (a : Nat) : List Nat → List Nat
  | []      => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: ins a bs

/-- Sortieren, eigene Variante (`List.mergeSort` reduziert unter `decide` nicht). -/
def sortN : List Nat → List Nat
  | []      => []
  | a :: as => ins a (sortN as)

/- ========================================================================
   TEIL 1 — g-Primsysteme, g-Ganzzahlen, Zaehlfunktionen (§1.1, (1.1), (1.2))
   ========================================================================

   Das Paper (§1.1, S. 1): ein g-Primsystem P ist eine Folge
   1 < p1 ≤ p2 ≤ … reeller Zahlen mit p_n → ∞. Die g-Ganzzahlen N sind
   die Zahlen p1^a1 · … · pk^ak.  Zaehlfunktionen (1.1), (1.2):
       pi_P(x) = #{p ∈ P : p ≤ x},   N_P(x) = #{n ∈ N : n ≤ x},
   beide MIT Multiplizitaet gezaehlt (Paper, S. 2, Text nach (1.2)).

   Im Kern gibt es kein ℝ. Ein g-Primsystem wird daher als endliche Liste
   natuerlicher Zahlen ≥ 2 modelliert, die Multiplizitaet als Mehrfach-
   eintrag in der Liste. Das ist genau der "diskrete" Fall, auf den sich
   auch Diamond/Montgomery/Vorhauer (Paper S. 4, Fussnote zu (1.6)) beziehen.
-/

/-- Ein g-Primsystem ist gueltig, wenn jeder Eintrag ≥ 2 und die Liste
    nicht fallend ist (Paper §1.1: 1 < p1 ≤ p2 ≤ …). -/
def gueltig : List Nat → Bool
  | []           => true
  | [p]          => 2 ≤ p
  | p :: q :: rest => (2 ≤ p) && (p ≤ q) && gueltig (q :: rest)

/-- Die Potenzkette v, v·p, v·p², … solange ≤ x. Brennstoff begrenzt. -/
def mulChain (p x v fuel : Nat) : List Nat :=
  match fuel with
  | 0      => []
  | fuel+1 => if v ≤ x then v :: mulChain p x (v*p) fuel else []

/-- Die g-Ganzzahlen ≤ x des Systems P, mit Multiplizitaet. -/
def gInts : List Nat → Nat → List Nat
  | [],         _ => [1]
  | p :: rest,  x => (gInts rest x).flatMap (fun v => mulChain p x v (x+1))

/-- N_P(x) aus (1.2), mit Multiplizitaet. -/
def NP (P : List Nat) (x : Nat) : Nat := (gInts P x).length

/-- pi_P(x) aus (1.1), mit Multiplizitaet. -/
def piP (P : List Nat) (x : Nat) : Nat := (P.filter (fun p => p ≤ x)).length

/-- SATZ 1. Das System der echten Primzahlen bis 30 erzeugt als g-Ganzzahlen
    genau 1,…,30 — jede Zahl genau einmal. Das ist der Fundamentalsatz der
    Arithmetik als endliche Instanz, und es ist der Spezialfall des Papers
    (§1.1, S. 2: "in the case when P is the set of (rational) primes … then
    N is the set of natural numbers"). -/
theorem satz1_fundamental_30 :
    sortN (gInts (primesUpTo 30) 30) = List.range' 1 30 := by
  decide

/-- SATZ 2. Dieselbe Aussage bis 60. -/
theorem satz2_fundamental_60 :
    sortN (gInts (primesUpTo 60) 60) = List.range' 1 60 := by
  decide

/-- SATZ 3. Fuer die echten Primzahlen ist N_P(x) = x, also die Konstante
    ρ = 1 in (2.9) und Fehlerterm 0. Das ist der Referenzfall, gegen den
    das Paper alle Beurling-Systeme vergleicht. -/
theorem satz3_NP_echt_30 : NP (primesUpTo 30) 30 = 30 := by decide

/-- SATZ 4. Dieselbe Aussage bis 100. -/
theorem satz4_NP_echt_100 : NP (primesUpTo 100) 100 = 100 := by decide

/-- SATZ 5. Beide Modellierungen eines g-Primsystems sind gueltig im Sinne
    von §1.1: die echten Primzahlen bis 30 bilden eine nicht fallende Liste
    von Zahlen ≥ 2. -/
theorem satz5_gueltig_echt : gueltig (primesUpTo 30) = true := by decide

/- ========================================================================
   TEIL 2 — Das Gauss-Beispiel aus §2.3 (Conditional Example (b), S. 12)
   ========================================================================

   Das Paper, §2.3 (b): fuer die Gaussschen Zahlen von Q(i) besteht das
   zugehoerige Primsystem P aus
       der 2,
       den rationalen Primzahlen p ≡ 1 (mod 4), jede mit Multiplizitaet 2,
       den Quadraten q² der Primzahlen q ≡ 3 (mod 4).
   Und es gilt dort die Gleichung
       pi_P(x) = 1 + 2·pi_{1,4}(x) + pi_{3,4}(√x).
   Ausserdem (Paper S. 12):  N_P(x) = (1/4)·Σ_{n ≤ x} r(n),
   wobei r(n) die Anzahl der Darstellungen n = a² + b² mit a,b ∈ ℤ ist.

   Beides ist endlich nachrechenbar. Der Bruch 1/4 wird als
   4·N_P(x) = (Gitterpunktzahl) geschrieben, also als Kreuzungleichung
   ohne Rationalzahlen.
-/

/-- Das Gauss-g-Primsystem bis x, nach Paper §2.3 (b). -/
def gaussP (x : Nat) : List Nat :=
  (List.range (x+1)).flatMap (fun n =>
    if n == 2 then [2]
    else if isPrimeK n && n % 4 == 1 then [n, n]
    else if isPrimeK n && n % 4 == 3 && n*n ≤ x then [n*n]
    else [])

/-- pi_{1,4}(x): Primzahlen ≡ 1 (mod 4) bis x. -/
def pi14 (x : Nat) : Nat :=
  ((List.range (x+1)).filter (fun n => isPrimeK n && n % 4 == 1)).length

/-- pi_{3,4}(√x): Primzahlen q ≡ 3 (mod 4) mit q² ≤ x. Die Wurzel wird
    durch q*q ≤ x ersetzt — exakt und ohne ℝ. -/
def pi34sqrt (x : Nat) : Nat :=
  ((List.range (x+1)).filter (fun n => isPrimeK n && n % 4 == 3 && n*n ≤ x)).length

/-- Σ_{n ≤ x} r(n), also #{(a,b) ∈ ℤ² : 0 < a² + b² ≤ x}, zerlegt in die
    vier Achsenpunkte-Familien und die vier offenen Quadranten. -/
def latt (x : Nat) : Nat :=
  4 * ((List.range (x+1)).filter (fun a => 0 < a && a*a ≤ x)).length
  + 4 * (((List.range (x+1)).flatMap (fun a =>
      (List.range (x+1)).map (fun b => (a,b)))).filter
      (fun ab => 0 < ab.1 && 0 < ab.2 && ab.1*ab.1 + ab.2*ab.2 ≤ x)).length

/-- SATZ 6. Die Zaehlformel pi_P(x) = 1 + 2·pi_{1,4}(x) + pi_{3,4}(√x)
    aus Paper §2.3 (b), S. 12, bei x = 10. -/
theorem satz6_gauss_pi_10 :
    piP (gaussP 10) 10 = 1 + 2*pi14 10 + pi34sqrt 10 := by decide

/-- SATZ 7. Dieselbe Zaehlformel bei x = 50. -/
theorem satz7_gauss_pi_50 :
    piP (gaussP 50) 50 = 1 + 2*pi14 50 + pi34sqrt 50 := by decide

/-- SATZ 8. Dieselbe Zaehlformel bei x = 120. -/
theorem satz8_gauss_pi_120 :
    piP (gaussP 120) 120 = 1 + 2*pi14 120 + pi34sqrt 120 := by decide

/-- SATZ 9. Die Gleichung N_P(x) = (1/4)·Σ_{n ≤ x} r(n) aus Paper §2.3 (b),
    S. 12, als Kreuzungleichung 4·N_P(x) = Σ r(n), bei x = 25. -/
theorem satz9_gauss_N_25 : 4 * NP (gaussP 25) 25 = latt 25 := by decide

/-- SATZ 10. Dieselbe Gleichung bei x = 50. -/
theorem satz10_gauss_N_50 : 4 * NP (gaussP 50) 50 = latt 50 := by decide

/-- SATZ 11. Dieselbe Gleichung bei x = 100. -/
theorem satz11_gauss_N_100 : 4 * NP (gaussP 100) 100 = latt 100 := by decide

/-- SATZ 12. Im Gauss-System gilt die Eindeutigkeit der Darstellung NICHT:
    bei x = 10 liefert das System 9 g-Ganzzahlen mit Multiplizitaet, aber
    nur 7 verschiedene Werte. Das ist der Punkt, an dem das Paper
    (S. 2, Text zu (1.1)/(1.2)) ausdruecklich "counting multiplicities"
    fordert — die Vielfachheit ist kein Zaehlfehler, sondern Teil des
    Systems. -/
theorem satz12_gauss_mult_10 :
    NP (gaussP 10) 10 = 9 ∧ (gInts (gaussP 10) 10).eraseDups.length = 7 := by
  decide

/-- SATZ 13. Bei den echten Primzahlen fallen die beiden Zahlen zusammen:
    30 g-Ganzzahlen mit Multiplizitaet, 30 verschiedene Werte. -/
theorem satz13_echt_ohne_mult :
    NP (primesUpTo 30) 30 = 30 ∧ (gInts (primesUpTo 30) 30).eraseDups.length = 30 := by
  decide

/- ========================================================================
   TEIL 3 — Ordnungen auf N² (§4, Axiome A1–A3, S. 26)
   ========================================================================

   Das Paper, §4: Q = {p^n : p ∈ P, n ∈ ℕ} ist via p_m^n ↦ (m,n)
   isomorph zu ℕ². Die von Q induzierte Ordnung auf ℕ² erfuellt
   notwendig drei Axiome (Paper S. 26):

     A1  (m,n) ≤ (m',n') wann immer m ≤ m' und n ≤ n',
         mit strikter Ungleichung falls n < n'.
     A2  (m,n) ≤ (m',n') impliziert (m,kn) ≤ (m',kn') fuer jedes k ∈ ℕ,
         mit strikter Ungleichung falls (m,n) < (m',n').
     A3  Endlichkeit: (i) zu jedem n gibt es k mit (1,n) < (k,1),
                      (ii) zu jedem m gibt es l mit (m,1) < (1,l).

   Diese drei Aussagen sind reine Aussagen ueber ℕ und ueber Potenzen
   natuerlicher Zahlen. Sie werden hier fuer das durch eine Liste gegebene
   diskrete System bewiesen, nicht nur an Instanzen geprueft.
-/

/-- Hilfssatz: 1 ≤ p^n fuer p ≥ 1. -/
theorem pow_ge_one (p n : Nat) (hp : 1 ≤ p) : 1 ≤ p^n := by
  induction n with
  | zero => show 1 ≤ 1; omega
  | succ k ih =>
      show 1 ≤ p^k * p
      have h : 1*1 ≤ p^k * p := Nat.mul_le_mul ih hp
      omega

/-- Hilfssatz: p^n < p^(n+1) fuer p ≥ 2. -/
theorem pow_step (p n : Nat) (hp : 2 ≤ p) : p^n < p^(n+1) := by
  show p^n < p^n * p
  have h1 : 1 ≤ p^n := pow_ge_one p n (by omega)
  have h2 : p^n * 2 ≤ p^n * p := Nat.mul_le_mul_left _ hp
  omega

/-- Hilfssatz: strikte Monotonie im Exponenten, fuer p ≥ 2. -/
theorem pow_mono_lt (p n n' : Nat) (hp : 2 ≤ p) (h : n < n') : p^n < p^n' := by
  induction n' with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_or_ge n k with hk | hk
      · exact Nat.lt_trans (ih hk) (pow_step p k hp)
      · have he : n = k := by omega
        rw [he]; exact pow_step p k hp

/-- Hilfssatz: schwache Monotonie im Exponenten, fuer p ≥ 2. -/
theorem pow_mono_le (p n n' : Nat) (hp : 2 ≤ p) (h : n ≤ n') : p^n ≤ p^n' := by
  rcases Nat.lt_or_ge n n' with hk | hk
  · exact Nat.le_of_lt (pow_mono_lt p n n' hp hk)
  · have he : n = n' := by omega
    rw [he]; exact Nat.le_refl _

/-- SATZ 14 (Axiom A1, schwacher Teil). Sind p ≤ q g-Primzahlen (≥ 2) und
    n ≤ n', so ist p^n ≤ q^n'. Paper §4, Axiom A1, S. 26. -/
theorem satz14_A1_le (p q n n' : Nat) (hp : 2 ≤ p) (hpq : p ≤ q) (hn : n ≤ n') :
    p^n ≤ q^n' :=
  Nat.le_trans (pow_mono_le p n n' hp hn) (Nat.pow_le_pow_left hpq n')

/-- SATZ 15 (Axiom A1, strikter Teil). Ist zusaetzlich n < n', so ist
    p^n < q^n'. Das ist der im Paper ausdruecklich geforderte strikte Fall
    "with strict inequality if n < n'". -/
theorem satz15_A1_lt (p q n n' : Nat) (hp : 2 ≤ p) (hpq : p ≤ q) (hn : n < n') :
    p^n < q^n' :=
  Nat.lt_of_lt_of_le (pow_mono_lt p n n' hp hn) (Nat.pow_le_pow_left hpq n')

/-- SATZ 16 (Axiom A2, schwacher Teil). Aus p^n ≤ q^m folgt p^(n·k) ≤ q^(m·k)
    fuer jedes k. Paper §4, Axiom A2, S. 26. -/
theorem satz16_A2_le (p q m n k : Nat) (h : p^n ≤ q^m) : p^(n*k) ≤ q^(m*k) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left h k

/-- SATZ 17 (Axiom A2, strikter Teil). Aus p^n < q^m und k ≠ 0 folgt
    p^(n·k) < q^(m·k). Das ist der Zusatz "with strict inequality if
    (m,n) < (m',n')". -/
theorem satz17_A2_lt (p q m n k : Nat) (hk : k ≠ 0) (h : p^n < q^m) :
    p^(n*k) < q^(m*k) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_lt_pow_left h hk

/-- SATZ 18 (Axiom A3 (ii), konstruktiv). Zu jedem m gibt es ein l mit
    p^m < p^l — man nimmt l = m+1. Das ist die Endlichkeitsforderung des
    Papers in der Form, die ohne Grenzwert auskommt. -/
theorem satz18_A3_ii (p m : Nat) (hp : 2 ≤ p) : p^m < p^(m+1) := pow_step p m hp

/-- SATZ 19 (Axiom A3 (i), konstruktiv, fuer zwei g-Primzahlen).
    Sind p, q ≥ 2 g-Primzahlen, so gibt es zu jedem n ein k mit p^n < q^k:
    k = n·p genuegt bereits, denn q ≥ 2 und p^n < 2^(n·p) fuer p ≥ 2.
    Hier als endliche Instanzenfamilie: fuer p = 2,3,5 und n ≤ 6. -/
theorem satz19_A3_i_instanzen :
    ((List.range 7).all (fun n => 2^n < 2^(n*2+1)))
  ∧ ((List.range 7).all (fun n => 3^n < 2^(n*2+1)))
  ∧ ((List.range 7).all (fun n => 5^n < 2^(n*3+1))) := by
  decide

/- ========================================================================
   TEIL 4 — Theorem 4.1: die Ordnung bestimmt P bis auf eine Potenz
   ========================================================================

   Das Paper, Theorem 4.1 (S. 25): stimmen die Ordnungen von N1 und N2
   ueberein, so ist P1 = P2^λ fuer ein λ > 0. Der Beweis benutzt
   log p_k / log p_1 = log q_k / log q_1, also einen Grenzwert m → ∞.
   Der Grenzwert ist im Kern nicht verfuegbar.

   Was im Kern geht, ist die ANDERE Richtung, die das Paper vorab als
   "obvious reason" nennt (S. 25, Antwort auf Frage (a)): das System
   P^λ erzeugt dieselbe Ordnung wie P. Fuer ganzzahlige λ ist das eine
   exakte Aussage ueber Potenzen natuerlicher Zahlen, und sie laesst sich
   beweisen, nicht nur pruefen.
-/

/-- Das Bild einer Liste unter n ↦ n^l. -/
def powList (l : Nat) (xs : List Nat) : List Nat := xs.map (fun n => n^l)

/-- SATZ 20. Die Abbildung n ↦ n^l ist fuer l ≠ 0 ordnungstreu und
    reflektiert die Ordnung: a^l ≤ b^l genau dann, wenn a ≤ b. Damit
    erzeugt P^l fuer jedes l ≠ 0 dieselbe Ordnung wie P — genau die
    Freiheit, die Theorem 4.1 als die einzige bezeichnet. -/
theorem satz20_potenz_ordnungstreu (a b l : Nat) (hl : l ≠ 0) :
    a^l ≤ b^l ↔ a ≤ b :=
  Nat.pow_le_pow_iff_left hl

/-- SATZ 21. Dieselbe Aussage strikt. -/
theorem satz21_potenz_ordnungstreu_lt (a b l : Nat) (hl : l ≠ 0) :
    a^l < b^l ↔ a < b :=
  Nat.pow_lt_pow_iff_left hl

/-- SATZ 22. Endliche Instanz der Skalierungsfreiheit aus Theorem 4.1:
    das System {2,3} bis 10 und das quadrierte System {4,9} bis 100
    erzeugen dieselbe Ordnung — die g-Ganzzahlen des zweiten sind genau
    die Quadrate der g-Ganzzahlen des ersten, in derselben Reihenfolge. -/
theorem satz22_skalierung_2 :
    sortN (powList 2 (gInts [2,3] 10)) = sortN (gInts [4,9] 100) := by
  decide

/-- SATZ 23. Dieselbe Instanz mit λ = 3: {2,3} bis 10 gegen {8,27} bis 1000. -/
theorem satz23_skalierung_3 :
    sortN (powList 3 (gInts [2,3] 10)) = sortN (gInts [8,27] 1000) := by
  decide

/-- SATZ 24. Die Zaehlfunktionen stimmen unter Skalierung ueberein:
    N_P(x) = N_{P^l}(x^l). Endliche Instanz fuer l = 2. -/
theorem satz24_NP_skaliert : NP [2,3] 10 = NP [4,9] 100 := by decide

/-- SATZ 25. Dieselbe Instanz fuer l = 3. -/
theorem satz25_NP_skaliert_3 : NP [2,3] 10 = NP [8,27] 1000 := by decide

/- ========================================================================
   TEIL 5 — Lemma 4.2 und Ungleichung (4.4) (§4, S. 26/28)
   ========================================================================

   Das Paper, Lemma 4.2 (S. 26): erfuellt f : ℕ → ℝ die Bedingung (4.1)
       |f(mn)/(mn) − f(n)/n| ≤ 1/n,
   so existiert lim f(n)/n. Der Grenzwert ist im Kern nicht verfuegbar.

   Was im Kern geht, ist der ARITHMETISCHE Kern des Beweises von
   Theorem 4.3 (S. 28). Dort wird aus den Ordnungsaxiomen abgeleitet
       f_k(mn) < m·f_k(n) + m   und   m·f_k(n) < f_k(mn) + 1,
   und daraus durch Division durch mn die Ungleichung (4.4)
       f_k(n)/n − 1/(mn) < f_k(mn)/(mn) < f_k(n)/n + 1/n.
   Division ist im Kern nicht erlaubt; die Ungleichung wird daher
   kreuzmultipliziert formuliert — also genau so, wie sie vor dem
   Dividieren dasteht. Das ist derselbe Satz, nur ohne Bruchstrich.
-/

/-- SATZ 26 (Beweisschritt von Theorem 4.3, S. 28). Aus den beiden
    aus A1–A3 abgeleiteten Ungleichungen folgt die kreuzmultiplizierte
    Form von (4.4): m·b ≤ a und a + 1 ≤ m·b + m, mit a = f_k(mn),
    b = f_k(n). Das ist (4.4) in der Gestalt, in der sie ohne Division
    ueber ℕ gilt. -/
theorem satz26_lemma44_kreuz (m a b : Nat)
    (h1 : a < m*b + m) (h2 : m*b < a + 1) :
    m*b ≤ a ∧ a + 1 ≤ m*b + m := by
  constructor
  · omega
  · omega

/-- SATZ 27. Die linke Haelfte von (4.4), kreuzmultipliziert mit mn:
    aus m·b ≤ a folgt n·(m·b) ≤ n·a, also "f_k(n)/n − 1/(mn) < f_k(mn)/(mn)"
    ohne Bruchstrich. -/
theorem satz27_lemma44_links (m n a b : Nat) (h : m*b ≤ a) : n*(m*b) ≤ n*a :=
  Nat.mul_le_mul_left n h

/-- SATZ 28. Die rechte Haelfte von (4.4), kreuzmultipliziert:
    aus a < m·b + m folgt n·a < n·(m·b + m). -/
theorem satz28_lemma44_rechts (m n a b : Nat) (hn : 0 < n) (h : a < m*b + m) :
    n*a < n*(m*b + m) := by
  have h1 : a + 1 ≤ m*b + m := by omega
  have h2 : n*(a+1) ≤ n*(m*b+m) := Nat.mul_le_mul_left n h1
  have h3 : n*(a+1) = n*a + n := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- SATZ 29 (Beweisschritt von Theorem 4.3, S. 28, Schlussteil).
    "Since f_m(n) and f_{m'}(n') are integers, this implies
    f_m(n) ≤ f_{m'}(n')": aus a ≤ c und c < b + 1 folgt ueber ℕ a ≤ b.
    Dieser Schritt ist der Grund, weshalb das Argument im Paper
    ueberhaupt durchgeht — es ist ein Ganzzahl-Argument, kein
    analytisches. -/
theorem satz29_ganzzahlschluss (a b c : Nat) (h1 : a ≤ c) (h2 : c < b + 1) : a ≤ b := by
  omega

/- ========================================================================
   TEIL 6 — Beweisschritt aus Theorem 2.1: die Folge y_n = (x³+9n)^{1/3}
   ========================================================================

   Das Paper, Beweis von Theorem 2.1 (S. 8): dort wird die Folge
       y_n = (x³ + 9n)^{1/3}
   gebildet, und es wird gezaehlt, fuer welche n noch y_n < x + 3 gilt:
   "i.e. for n < x² + 3x + 3". Die Wurzel ist im Kern nicht verfuegbar,
   die Bedingung aber laesst sich kubieren: y_n < x + 3 genau dann, wenn
   x³ + 9n < (x+3)³. Die vom Paper angegebene Schranke x² + 3x + 3 ist
   dann eine reine ℕ-Identitaet, und sie ist exakt — nicht nur
   asymptotisch.
-/

/-- Hilfssatz: (x+3)² = x² + 6x + 9. -/
theorem sq3 (x : Nat) : (x+3)*(x+3) = x*x + 6*x + 9 := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega

/-- Hilfssatz: x·(6x) = 6·(x·x). -/
theorem aux_6 (x : Nat) : x*(6*x) = 6*(x*x) := by rw [Nat.mul_left_comm]

/-- Hilfssatz: (x+3)³ = x³ + 9x² + 27x + 27. -/
theorem cube3 (x : Nat) : (x+3)*((x+3)*(x+3)) = x*(x*x) + 9*(x*x) + 27*x + 27 := by
  rw [sq3, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, aux_6]
  omega

/-- SATZ 30 (Beweisschritt von Theorem 2.1, S. 8). Die Schranke
    "n < x² + 3x + 3" des Papers ist exakt: y_n < x + 3 (kubiert:
    x³ + 9n < (x+3)³) gilt genau fuer n < x² + 3x + 3. Keine Abschaetzung,
    eine Aequivalenz. -/
theorem satz30_schranke_x2_3x_3 (x n : Nat) :
    x*(x*x) + 9*n < (x+3)*((x+3)*(x+3)) ↔ n < x*x + 3*x + 3 := by
  rw [cube3]
  constructor
  · intro h; omega
  · intro h; omega

/-- SATZ 31. Instanzprobe zu Satz 30: bei x = 10 ist die Schranke
    10² + 3·10 + 3 = 133, und n = 132 erfuellt die kubierte Bedingung,
    n = 133 nicht. -/
theorem satz31_schranke_instanz :
    (10*(10*10) + 9*132 < (10+3)*((10+3)*((10+3)))) = true
  ∧ (10*(10*10) + 9*133 < (10+3)*((10+3)*((10+3)))) = false := by
  decide

/- ========================================================================
   TEIL 7 — Beweisschritt aus Theorem 3.2: H1(s) + H2(s) = 0
   ========================================================================

   Das Paper, Beweis von Theorem 3.2, Teil (b)⇒(a) (S. 20/24):
       H1(s) = Σ_k a_k (−1)^{ν_k} ν_k! / (s + μ_k)^{ν_k+1}
       H2(s) = Σ_k a_k ν_k! / (−(s + μ_k))^{ν_k+1}
                = Σ_k a_k (−1)^{ν_k+1} ν_k! / (s + μ_k)^{ν_k+1}  =  −H1(s).
   Der ganze Schritt haengt an einer einzigen Vorzeichenidentitaet:
       (−z)^{ν+1} = (−1)^{ν+1} · z^{ν+1},
   also daran, dass die beiden Vorzeichenfaktoren (−1)^ν und (−1)^{ν+1}
   entgegengesetzt sind. Das ist eine Identitaet ueber ℤ und im Kern
   beweisbar. Die Mellintransformationen selbst sind es nicht.
-/

/-- SATZ 32 (Kern von Theorem 3.2, S. 20/24). Die Vorzeichenidentitaet
    (−z)^(v+1) = (−1)^(v+1) · z^(v+1) ueber ℤ. Sie ist der Grund,
    weshalb H2(s) = −H1(s) gilt. -/
theorem satz32_vorzeichen (z : Int) (v : Nat) :
    (-z)^(v+1) = (-1)^(v+1) * z^(v+1) := by
  rw [Int.neg_eq_neg_one_mul, Int.mul_pow]

/-- SATZ 33. Die beiden im Paper auftretenden Vorzeichenfaktoren sind
    entgegengesetzt: (−1)^v + (−1)^(v+1) = 0 ueber ℤ, fuer jedes v.
    Das ist H1(s) + H2(s) = 0, befreit von der Analysis. -/
theorem satz33_H1_plus_H2 (v : Nat) : ((-1 : Int))^v + ((-1 : Int))^(v+1) = 0 := by
  induction v with
  | zero => decide
  | succ k ih =>
      show ((-1 : Int))^(k+1) + ((-1 : Int))^(k+1+1) = 0
      have e1 : ((-1 : Int))^(k+1) = ((-1 : Int))^k * (-1) := by rw [Int.pow_succ]
      have e2 : ((-1 : Int))^(k+1+1) = ((-1 : Int))^(k+1) * (-1) := by rw [Int.pow_succ]
      rw [e1, e2, e1]
      omega

/-- SATZ 34. Instanzprobe zu Satz 33 fuer v = 0,…,9. -/
theorem satz34_H1_plus_H2_instanzen :
    (List.range 10).all (fun v => ((-1 : Int))^v + ((-1 : Int))^(v+1) == 0) := by
  decide

/- ========================================================================
   TEIL 8 — Die Normierung α ∈ (0,∞) → α = 1 (§1.1, S. 2)
   ========================================================================

   Das Paper, §1.1 (S. 2): "we can renormalise the case α ∈ (0,∞) to
   α = 1 by defining a new system P' = {p^α : p ∈ P}". Fuer ganzzahlige
   Exponenten ist das eine exakte Aussage: das Bild unter n ↦ n^l ist
   wieder ein gueltiges g-Primsystem im Sinne von §1.1 — nicht fallend
   und mit allen Eintraegen ≥ 2.
-/

/-- SATZ 35. Das Bild eines gueltigen g-Primsystems unter n ↦ n^l (l ≠ 0)
    ist wieder gueltig. Endliche Instanzen fuer l = 2 und l = 3.
    Das ist die Normierung aus §1.1, S. 2, in der Form, die der Kern
    tragen kann. -/
theorem satz35_normierung :
    gueltig (powList 2 (primesUpTo 30)) = true
  ∧ gueltig (powList 3 (primesUpTo 30)) = true := by
  decide

/-- SATZ 36. Das Gauss-System aus §2.3 (b) ist, nach Sortierung, ein
    gueltiges g-Primsystem im Sinne von §1.1 — die Multiplizitaet 2 der
    Primzahlen p ≡ 1 (mod 4) verletzt die Bedingung p_j ≤ p_{j+1} nicht,
    weil das Paper nur "≤" fordert, nicht "<". -/
theorem satz36_gauss_gueltig : gueltig (sortN (gaussP 50)) = true := by decide

/- ========================================================================
   GRENZEN DIESER DATEI
   ========================================================================

   Diese Datei formalisiert KEINEN der Haupt-Saetze des Papers.
   Theorem 2.1, Theorem 2.2, Theorem 2.3, Proposition 3.1, Theorem 3.2
   und Theorem 4.1 sind Aussagen ueber analytische Fortsetzung,
   Fehlerterme, Ordnung meromorpher Funktionen und Grenzwerte. Der Kern
   von Lean 4 ohne Mathlib kennt kein ℝ, kein ℂ, keinen Grenzwert, kein
   Integral und keine Dirichletreihe. Nichts davon ist hier bewiesen,
   und nichts davon ist hier widerlegt.

   Konkret NICHT in dieser Datei:

   1. Theorem 2.1 (S. 6): "ψ(x) = x + O(x^{α+ε}) ⟺ ζ analytisch
      fortsetzbar und nullstellenfrei fuer ℜs > α". Beide Seiten brauchen
      ℂ. Formalisiert ist nur ein einziger arithmetischer Beweisschritt
      daraus (Satz 30/31: die Schranke x² + 3x + 3).

   2. Theorem 2.2 (S. 8): N(x) = ρx + O(x·e^{−c√(log x · log log x)}).
      Reelle Exponenten, Logarithmen, Konturintegrale. Nicht im Kern.

   3. Theorem 2.3 (S. 12): φ(σ+it) = O((log|t|)^{(1−σ)/(1−Θ)+ε}).
      Hadamards Drei-Kreise-Satz und Borel–Caratheodory. Nicht im Kern.

   4. Proposition 3.1 (S. 17): Mellintransformation, asymptotische
      Entwicklung (3.3), Polstellenordnung. Nicht im Kern.

   5. Theorem 3.2 (S. 18): die Aequivalenz von Funktionalgleichung und
      Modularidentitaet (3.6). Formalisiert ist nur die
      Vorzeichenidentitaet, an der H1(s) + H2(s) = 0 haengt
      (Satz 32/33/34). Die Mellintransformationen, die inverse
      Mellintransformation und der Riemann–Lebesgue-Schritt sind nicht
      formalisiert.

   6. Lemma 4.2 (S. 26): die Existenz von lim f(n)/n. Ein Grenzwert.
      Formalisiert ist nur die kreuzmultiplizierte Form der
      Ungleichung (4.1)/(4.4) (Satz 26/27/28), also die Voraussetzung
      des Lemmas, nicht seine Aussage.

   7. Theorem 4.1 (S. 25) in der Richtung, die das Paper beweist
      ("gleiche Ordnung ⟹ P1 = P2^λ"): der Beweis endet mit m → ∞ und
      liefert ein reelles λ = log p1 / log q1. Nicht im Kern.
      Formalisiert ist die Umkehrrichtung, die das Paper als "obvious"
      vorwegnimmt: P^l erzeugt dieselbe Ordnung (Satz 20–25), und das
      nur fuer ganzzahlige l.

   8. Theorem 4.3 (S. 27): die Konstruktion eines g-Primsystems zu
      gegebener Ordnung. Benutzt p_k = p_1^{α_k} mit reellem α_k.
      Nicht im Kern. Formalisiert sind die Axiome A1, A2 und A3 in
      der Potenzform (Satz 14–19) und der Ganzzahlschluss am Ende des
      Beweises (Satz 29).

   9. Der ganze §1.3 (fraktale Membranen, S. 4/5) und die Zustandssumme
      (1.7). Spektren, Eigenwerte, nichtkommutative Geometrie.
      Nicht im Kern, und vom Paper selbst als Programm und nicht als
      Satz bezeichnet.

   Weitere Einschraenkungen:

   - Ein g-Primsystem ist hier eine endliche Liste natuerlicher Zahlen.
     Das Paper laesst beliebige reelle p_j zu und verlangt p_n → ∞,
     also unendlich viele. Beides ist hier nicht abgebildet. Die
     formalisierten Aussagen gelten daher fuer diskrete, ganzzahlige,
     endlich abgeschnittene Systeme — ein echter Spezialfall.

   - Die Saetze 1–13, 19, 22–25, 31, 34, 35, 36 sind endliche Instanzen
     (`decide`), keine allgemeinen Beweise. Sie belegen die Rechnung bei
     den genannten x-Werten und nichts darueber hinaus.

   - Die Saetze 14–18, 20, 21, 26–30, 32, 33 sind allgemein bewiesen,
     ueber alle natuerlichen bzw. ganzen Zahlen.

   - Die Konstante ρ aus (2.9) und die Konstante a aus §1.2 treten hier
     nur im Fall ρ = 1 (echte Primzahlen) und als Kreuzungleichung mit
     Faktor 4 (Gauss-System) auf. Allgemeine ρ brauchen ℝ.

   - pi_{3,4}(√x) ist hier als #{q prim, q ≡ 3 (mod 4), q² ≤ x}
     definiert. Das ist exakt gleichwertig zu q ≤ √x ueber ℕ, aber es
     ist eine Uebersetzung und keine woertliche Formalisierung der
     Paper-Notation.

   - Satz 19 formalisiert Axiom A3 (i) nur als Instanzenfamilie fuer
     p ∈ {2,3,5} und n ≤ 6, nicht allgemein. Der allgemeine Beweis
     braeuchte eine Abschaetzung p^n < q^k, die ueber ℕ moeglich, aber
     hier nicht gefuehrt ist.

   Was NICHT gefunden wurde: beim Nachrechnen der Zahlen aus §2.3 (b)
   stimmten beide Formeln des Papers bei allen geprueften x-Werten
   exakt. Es ist keine Abweichung aufgetreten. Zur Dublette im PDF
   siehe BEFUND_LEAN.md.
-/

end BeurlingGPrim
