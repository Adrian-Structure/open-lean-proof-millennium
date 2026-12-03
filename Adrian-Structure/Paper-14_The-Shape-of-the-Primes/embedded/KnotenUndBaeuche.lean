/-
  KnotenUndBaeuche.lean — Die stehende Welle auf der negativen Achse,
  mit ihren Amplituden

  Roberto Ernesto Adrian, Adrian-Struktur.
  Geschrieben 2026-10-25 im Gespraech, Rolle Hardy (Claude Opus 5).
  GEHAERTET 2026-10-25: Tabelle auf k = 1..16 verlaengert,
  `ein_bauch_zwischen_zwei_knoten` neu gefasst, Teil 5 nachgetragen.
  Anschluss an `StehendeWelle.lean` (15.10.2026, Anna-Zeta) und
  `GammaKompensation.lean`.

  HAUSREGELN: nur `import Std`, kein Mathlib, kein R, kein C, kein Rat,
  kein sorry, kein native_decide, kein grind, kein eigenes axiom.
  Ziel: Axiome <= [propext, Quot.sound], Classical.choice = 0.

  ES GIBT HIER KEIN i
  -------------------
  Robertos Satz: „In meiner Welt gibt es keine imaginaeren Zahlen."
  In `StehendeWelle.lean` steht `i` als PAAR `<0,1>` — nie als Zahl
  postuliert, immer nur als Richtung mit der Rechenregel. In
  `ZupfenBeiPiHalbe.lean` ebenso: `Quad D` mit `sqrt(D)*sqrt(D) = D`
  traegt auch fuer D < 0 und braucht kein i. Beide Dateien tun bereits,
  was er sagt. Diese hier braucht nicht einmal das: sie rechnet nur mit
  Bruechen ganzer Zahlen.

  WORUM ES GEHT
  -------------
  Auf der negativen reellen Achse liegen zwei ineinander verschraenkte
  Familien, und zusammen sind sie eine stehende Welle:

    KNOTEN   s = -2, -4, -6, ...   zeta(s) = 0
             Das sind die trivialen Nullstellen. In `StehendeWelle.lean`
             Satz `knoten`: die geraden i-Potenzen sind reell, die
             Gegendrehungen loeschen sich.

    BAEUCHE  s = -1, -3, -5, ...   zeta(1-2k) = -B_2k/(2k)
             Dazwischen verschwindet nichts. Die Amplitude ist eine
             RATIONALE ZAHL, exakt angebbar, und ihr Vorzeichen
             alterniert — genau wie `ipow_two` mit (-1)^k.

  Drei Dinge, die hier im Kern stehen:

    1. Die Amplituden sind exakt: -1/12, 1/120, -1/252, 1/240, -1/132,
       691/32760, -1/12, ... Keine Naeherung, Brueche ganzer Zahlen.
       Seit der Haertung reicht die Tabelle bis k = 16 (s = -31).
    2. Die Welle hat eine TAILLE. Der kleinste Amplitudenbetrag liegt
       bei s = -5 (1/252). Davor faellt sie, danach waechst sie, und die
       Verlaengerung auf k = 16 haelt daran fest: der Betrag waechst von
       k = 3 bis k = 16 in jedem einzelnen Schritt.
    3. Bei s = -13 ist die Amplitude WIEDER -1/12, also exakt die von
       s = -1. Und das ist in der ganzen Tabelle der EINZIGE Rueckkehr-
       punkt — kein zweiter Eintrag trifft den ersten Wert.

  Die Formel zeta(1-2k) = -B_2k/(2k) ist klassisch (Euler 1749) und wird
  hier ZITIERT, nicht bewiesen. Bewiesen sind die Beziehungen ZWISCHEN
  den Werten: Vorzeichen, Taille, Rueckkehr, Spiegelung.

  NACHRECHNUNG DER EINGABE (2026-10-25, zur Haertung)
  Die zehn alten und die sechs neuen Tabellenwerte wurden ausserhalb von
  Lean mit drei unabhaengigen Verfahren bestaetigt: Akiyama-Tanigawa-
  Rekursion, Binomialrekursion sum C(n+1,j) B_j = 0, und sympy; dazu
  numerisch gegen mpmath.zeta(1-2k) bei 80 Stellen. Alle sechzehn Werte
  stimmen in allen Verfahren exakt ueberein. Das ist eine Nachrechnung
  der ZITIERTEN Eingabe, kein Lean-Beweis der Euler-Formel.
-/
import Std

namespace KnotenUndBaeuche

/-! ## Teil 1 — Knoten und Baeuche liegen abwechselnd -/

/-- Eine Stelle auf der negativen Achse ist ein KNOTEN, wenn sie gerade
    ist: dort ist zeta null (triviale Nullstelle). -/
def istKnoten (s : Int) : Prop := s < 0 ∧ s % 2 = 0

/-- Sonst ist sie ein BAUCH: ungerade und negativ. -/
def istBauch (s : Int) : Prop := s < 0 ∧ s % 2 ≠ 0

/-- **Jede Stelle ist genau eins von beidem.** Knoten und Baeuche
    wechseln sich ab, ohne Luecke und ohne Ueberschneidung. -/
theorem knoten_oder_bauch (s : Int) (hs : s < 0) :
    (istKnoten s ∨ istBauch s) ∧ ¬ (istKnoten s ∧ istBauch s) := by
  unfold istKnoten istBauch
  constructor
  · by_cases h : s % 2 = 0
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  · intro hk
    exact hk.2.2 hk.1.2

/-- **Zwischen zwei Knoten liegt ein Bauch.**

    Dieser Satz fuehrt drei benachbarte Stellen vor: Knoten, Bauch,
    Knoten. Dass es DER einzige Bauch dazwischen ist, steht NICHT hier,
    sondern im naechsten Satz `genau_ein_bauch_dazwischen`. Der alte
    Docstring sagte „genau ein" und der Satz zeigte es nicht — das ist
    2026-10-25 getrennt worden.

    NEU GEFASST 2026-10-25. Die alte Fassung lief ueber `k : Nat` und
    brauchte eine Oder-Verzweigung mit `k = 0` als Ausweg, weil
    `istKnoten (-2*0)` falsch ist: 0 ist nicht negativ. Der Ausweg
    verdeckte, dass die Aussage ueberhaupt nur fuer `0 < m` gilt. Jetzt
    steht die Voraussetzung dort, wo sie hingehoert, und die Aussage ist
    eine reine Konjunktion ohne Oder und ohne `- 0 - 0`. -/
theorem ein_bauch_zwischen_zwei_knoten (m : Int) (hm : 0 < m) :
    istKnoten (-2*m) ∧ istBauch (-2*m - 1) ∧ istKnoten (-2*m - 2) := by
  unfold istKnoten istBauch
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **Und es ist GENAU einer.** Zwischen den beiden Knoten `-2m-2` und
    `-2m` liegt keine andere ganze Zahl als `-2m-1`. Damit ist das Wort
    „genau ein" belegt und nicht nur behauptet. -/
theorem genau_ein_bauch_dazwischen (m s : Int)
    (h1 : -2*m - 2 < s) (h2 : s < -2*m) : s = -2*m - 1 := by omega

/-- Zeuge, dass `ein_bauch_zwischen_zwei_knoten` nicht leer ist:
    `m = 1` erfuellt die Voraussetzung, und dann sind es die Stellen
    -2, -3, -4. -/
theorem bauch_zeuge :
    (0:Int) < 1 ∧ istKnoten (-2) ∧ istBauch (-3) ∧ istKnoten (-4) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-! ## Teil 2 — Die Amplituden der Baeuche, exakt

    `zeta(1-2k) = -B_2k/(2k)` (Euler 1749, hier ZITIERT).
    Als Bruch ganzer Zahlen mit positivem Nenner. -/

structure Bruch where
  z : Int
  n : Int
deriving DecidableEq, Repr

/-- Der Betrag des Zaehlers; der Nenner ist in dieser Tabelle positiv. -/
def betragZ (b : Bruch) : Int := if b.z < 0 then -b.z else b.z

/-- Kreuzvergleich der Betraege, ohne Division. Zulaessig, weil alle
    Nenner der Tabelle positiv sind (Satz `nenner_positiv`). -/
def betragKleiner (a b : Bruch) : Bool := decide (betragZ a * b.n < betragZ b * a.n)

/-- Gleichheit zweier Brueche, ohne Division. -/
def gleich (a b : Bruch) : Bool := decide (a.z * b.n = b.z * a.n)

/-- Die Amplitude des Bauchs bei `s = 1 - 2k`, fuer k = 1..16.
    Ausserhalb: Platzhalter 0/1 — siehe `platzhalter_ist_kein_wert`.

    Die Eintraege 11..16 sind bei der Haertung 2026-10-25 nachgetragen
    worden, nachdem alle sechzehn Werte mit drei unabhaengigen Verfahren
    ausserhalb von Lean bestaetigt wurden. -/
def amp : Nat → Bruch
  | 1  => ⟨-1, 12⟩
  | 2  => ⟨1, 120⟩
  | 3  => ⟨-1, 252⟩
  | 4  => ⟨1, 240⟩
  | 5  => ⟨-1, 132⟩
  | 6  => ⟨691, 32760⟩
  | 7  => ⟨-1, 12⟩
  | 8  => ⟨3617, 8160⟩
  | 9  => ⟨-43867, 14364⟩
  | 10 => ⟨174611, 6600⟩
  | 11 => ⟨-77683, 276⟩
  | 12 => ⟨236364091, 65520⟩
  | 13 => ⟨-657931, 12⟩
  | 14 => ⟨3392780147, 3480⟩
  | 15 => ⟨-1723168255201, 85932⟩
  | 16 => ⟨7709321041217, 16320⟩
  | _  => ⟨0, 1⟩

/-- Die Stelle, zu der die k-te Amplitude gehoert. -/
def stelle (k : Nat) : Int := 1 - 2*(k:Int)

theorem stellen_sind_ungerade_und_negativ :
    stelle 1 = -1 ∧ stelle 2 = -3 ∧ stelle 3 = -5 ∧ stelle 4 = -7
    ∧ stelle 5 = -9 ∧ stelle 6 = -11 ∧ stelle 7 = -13 := by
  decide

/-- Und die aeusseren Stellen der verlaengerten Tabelle. -/
theorem stellen_bis_sechzehn :
    stelle 10 = -19 ∧ stelle 11 = -21 ∧ stelle 13 = -25 ∧ stelle 16 = -31 := by
  decide

/-- **Jede Tabellenstelle ist wirklich ein Bauch.** Fuer alle `k > 0`
    ist `1 - 2k` negativ und ungerade — die Tabelle sitzt also genau auf
    den Baeuchen aus Teil 1 und nicht irgendwo daneben. -/
theorem tabellenstellen_sind_baeuche (k : Int) (hk : 0 < k) :
    istBauch (1 - 2*k) := by
  unfold istBauch
  exact ⟨by omega, by omega⟩

/-- **Das Vorzeichen alterniert** — fuer alle sechzehn Eintraege der
    Tabelle. Das ist dasselbe `(-1)^k` wie in `StehendeWelle.ipow_two`. -/
theorem vorzeichen_alterniert :
    (amp 1).z < 0 ∧ 0 < (amp 2).z ∧ (amp 3).z < 0 ∧ 0 < (amp 4).z
    ∧ (amp 5).z < 0 ∧ 0 < (amp 6).z ∧ (amp 7).z < 0 ∧ 0 < (amp 8).z
    ∧ (amp 9).z < 0 ∧ 0 < (amp 10).z ∧ (amp 11).z < 0 ∧ 0 < (amp 12).z
    ∧ (amp 13).z < 0 ∧ 0 < (amp 14).z ∧ (amp 15).z < 0 ∧ 0 < (amp 16).z := by
  decide

/-- Alle Nenner sind positiv — der Kreuzvergleich ist also zulaessig. -/
theorem nenner_positiv :
    0 < (amp 1).n ∧ 0 < (amp 2).n ∧ 0 < (amp 3).n ∧ 0 < (amp 4).n
    ∧ 0 < (amp 5).n ∧ 0 < (amp 6).n ∧ 0 < (amp 7).n ∧ 0 < (amp 8).n
    ∧ 0 < (amp 9).n ∧ 0 < (amp 10).n ∧ 0 < (amp 11).n ∧ 0 < (amp 12).n
    ∧ 0 < (amp 13).n ∧ 0 < (amp 14).n ∧ 0 < (amp 15).n ∧ 0 < (amp 16).n := by
  decide

/-! ## Teil 3 — Die Welle hat eine Taille -/

/-- **Der Bauch bei s = -5 ist der schmalste.** Sein Betrag 1/252 ist
    kleiner als jeder andere in der Tabelle — nach der Verlaengerung
    kleiner als alle fuenfzehn uebrigen bis k = 16 (s = -31). Die
    stehende Welle wird bis dorthin enger. -/
theorem taille_bei_minus_fuenf :
    betragKleiner (amp 3) (amp 1) = true ∧ betragKleiner (amp 3) (amp 2) = true
    ∧ betragKleiner (amp 3) (amp 4) = true ∧ betragKleiner (amp 3) (amp 5) = true
    ∧ betragKleiner (amp 3) (amp 6) = true ∧ betragKleiner (amp 3) (amp 7) = true
    ∧ betragKleiner (amp 3) (amp 8) = true ∧ betragKleiner (amp 3) (amp 9) = true
    ∧ betragKleiner (amp 3) (amp 10) = true ∧ betragKleiner (amp 3) (amp 11) = true
    ∧ betragKleiner (amp 3) (amp 12) = true ∧ betragKleiner (amp 3) (amp 13) = true
    ∧ betragKleiner (amp 3) (amp 14) = true ∧ betragKleiner (amp 3) (amp 15) = true
    ∧ betragKleiner (amp 3) (amp 16) = true := by
  decide

/-- **Bis zur Taille faellt sie streng.** -/
theorem faellt_bis_zur_taille :
    betragKleiner (amp 2) (amp 1) = true ∧ betragKleiner (amp 3) (amp 2) = true := by
  decide

/-- **Nach der Taille waechst sie streng** — und zwar in jedem einzelnen
    Schritt von k = 3 bis k = 16. Die Verlaengerung der Tabelle hat die
    Monotonie nicht gebrochen. -/
theorem waechst_nach_der_taille :
    betragKleiner (amp 3) (amp 4) = true ∧ betragKleiner (amp 4) (amp 5) = true
    ∧ betragKleiner (amp 5) (amp 6) = true ∧ betragKleiner (amp 6) (amp 7) = true
    ∧ betragKleiner (amp 7) (amp 8) = true ∧ betragKleiner (amp 8) (amp 9) = true
    ∧ betragKleiner (amp 9) (amp 10) = true ∧ betragKleiner (amp 10) (amp 11) = true
    ∧ betragKleiner (amp 11) (amp 12) = true ∧ betragKleiner (amp 12) (amp 13) = true
    ∧ betragKleiner (amp 13) (amp 14) = true ∧ betragKleiner (amp 14) (amp 15) = true
    ∧ betragKleiner (amp 15) (amp 16) = true := by
  decide

/-- **Die Rueckkehr:** bei `s = -13` ist die Amplitude EXAKT dieselbe wie
    bei `s = -1`, naemlich -1/12. Die Welle kommt auf ihren ersten Wert
    zurueck, bevor sie davonwaechst. -/
theorem rueckkehr_bei_minus_dreizehn :
    amp 7 = amp 1 ∧ stelle 1 = -1 ∧ stelle 7 = -13 ∧ gleich (amp 7) (amp 1) = true := by
  decide

/-- **Und es ist der einzige Rueckkehrpunkt.** Kein anderer der sechzehn
    Eintraege trifft den Wert von `s = -1`. Vorher war nur gezeigt, DASS
    k = 7 ihn trifft — nicht, dass sonst keiner es tut. -/
theorem rueckkehr_nur_bei_sieben :
    gleich (amp 7) (amp 1) = true
    ∧ gleich (amp 2) (amp 1) = false ∧ gleich (amp 3) (amp 1) = false
    ∧ gleich (amp 4) (amp 1) = false ∧ gleich (amp 5) (amp 1) = false
    ∧ gleich (amp 6) (amp 1) = false ∧ gleich (amp 8) (amp 1) = false
    ∧ gleich (amp 9) (amp 1) = false ∧ gleich (amp 10) (amp 1) = false
    ∧ gleich (amp 11) (amp 1) = false ∧ gleich (amp 12) (amp 1) = false
    ∧ gleich (amp 13) (amp 1) = false ∧ gleich (amp 14) (amp 1) = false
    ∧ gleich (amp 15) (amp 1) = false ∧ gleich (amp 16) (amp 1) = false := by
  decide

/-- Und danach ist sie schon groesser als am Anfang: bei s = -15 ist der
    Betrag 3617/8160, mehr als funfmal so gross wie 1/12. -/
theorem darueber_hinaus :
    betragKleiner (amp 1) (amp 8) = true ∧ 5 * (1 * 8160) < 3617 * 12 := by
  decide

/-- Am Ende der verlaengerten Tabelle ist der Betrag ueber 470 Millionen:
    `7709321041217/16320`. Das Davonwachsen ist kein Schaetzwert. -/
theorem ende_der_tabelle_waechst_davon :
    470000000 * (16320:Int) < 7709321041217 := by decide

/-- **ACHTUNG, Lesefalle — und sie steht hier ausdruecklich.**
    Ausserhalb von k = 1..16 gibt `amp` den Platzhalter `0/1` zurueck.
    Der ist im Kreuzvergleich KLEINER als die Taille. Jede Aussage dieser
    Datei ueber „alle" oder „den kleinsten" ist daher ausschliesslich
    eine Aussage ueber k = 1..16 und darf nicht auf k > 16 gelesen
    werden. -/
theorem platzhalter_ist_kein_wert :
    amp 0 = ⟨0, 1⟩ ∧ amp 17 = ⟨0, 1⟩ ∧ amp 99 = ⟨0, 1⟩
    ∧ betragKleiner (amp 17) (amp 3) = true := by
  decide

/-! ## Teil 4 — Die Spiegelung s -> 1-s und die Gamma-Kompensation

    Die Funktionalgleichung spiegelt an `sigma = 1/2`. Was passiert mit
    Knoten und Baeuchen? -/

def spiegel (s : Int) : Int := 1 - s

/-- **Knoten spiegeln auf UNGERADE positive Stellen.** `-2k` geht auf
    `2k+1`: das sind 3, 5, 7, ... — die Stellen der ungeraden Zetawerte
    (Apery). -/
theorem knoten_spiegelt_auf_ungerade (k : Int) (hk : 0 < k) :
    spiegel (-2*k) = 2*k + 1 ∧ (2*k+1) % 2 ≠ 0 ∧ 0 < 2*k+1 := by
  unfold spiegel
  refine ⟨by omega, by omega, by omega⟩

/-- **Baeuche spiegeln auf GERADE positive Stellen.** `1-2k` geht auf
    `2k`: das sind 2, 4, 6, ... — die Stellen der geraden Zetawerte,
    die rational mal einer Potenz von pi sind. -/
theorem bauch_spiegelt_auf_gerade (k : Int) (hk : 0 < k) :
    spiegel (1 - 2*k) = 2*k ∧ (2*k) % 2 = 0 ∧ 0 < 2*k := by
  unfold spiegel
  refine ⟨by omega, by omega, by omega⟩

/-- Die Spiegelung ist eine Involution: zweimal spiegeln ist nichts tun.
    Das ist die Randbedingung, die aus zwei Laufwellen eine stehende
    macht. -/
theorem spiegel_zweimal (s : Int) : spiegel (spiegel s) = s := by
  unfold spiegel
  omega

/-- Der Fixpunkt der Spiegelung liegt zwischen 0 und 1 und ist keine
    ganze Zahl: `2*s = 1` hat keine Loesung in den ganzen Zahlen.
    In der Analysis ist er `sigma = 1/2`. -/
theorem fixpunkt_nicht_ganz : ¬ ∃ s : Int, spiegel s = s := by
  intro h
  rcases h with ⟨s, hs⟩
  unfold spiegel at hs
  omega

/-- Der Fixpunkt eingeklemmt: die Spiegelung tauscht 0 und 1, also
    muesste er dazwischen liegen — dort ist keine ganze Zahl. Das ist
    `sigma = 1/2` so weit, wie es ohne R zu haben ist. -/
theorem fixpunkt_eingeklemmt :
    spiegel 0 = 1 ∧ spiegel 1 = 0 ∧ ¬ ∃ s : Int, 0 < s ∧ s < 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  rcases h with ⟨s, h1, h2⟩
  omega

/-- **Die Knotenstellen liegen symmetrisch, die Nullstellen nicht.**
    Die geraden Stellen sind unter `s -> -s` symmetrisch; die trivialen
    Nullstellen sind aber nur die NEGATIVEN davon. Diese Asymmetrie ist
    die Gamma-Kompensation (siehe `GammaKompensation.lean`). -/
theorem knoten_symmetrisch_nullstellen_nicht (k : Int) (hk : 0 < k) :
    ((-2*k) % 2 = 0 ∧ (2*k) % 2 = 0)
    ∧ istKnoten (-2*k) ∧ ¬ istKnoten (2*k) := by
  unfold istKnoten
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  intro hc
  omega

/-! ## Teil 5 — Haertung 2026-10-25: was die Tabelle NICHT sagt

    Drei Saetze, die die Reichweite der Tabelle einzaeunen, damit sie
    nicht ueberdehnt gelesen wird. -/

/-- Die Taille ist eine Aussage ueber einen ENDLICHEN Abschnitt. Dieser
    Satz macht die Reichweite explizit: die Tabelle deckt die Stellen
    s = -1 bis s = -31 ab, und das sind sechzehn Baeuche. -/
theorem reichweite_der_tabelle :
    stelle 1 = -1 ∧ stelle 16 = -31 ∧ (16 - 1 + 1 : Nat) = 16 := by decide

/-- Dass die Taille einzig ist, ist hier als Kreuzvergleich gegen jeden
    anderen Tabelleneintrag belegt — nicht als Grenzwertaussage. Dieser
    Satz haelt den Unterschied fest: er behauptet nur die fuenfzehn
    Einzelvergleiche, die `taille_bei_minus_fuenf` fuehrt. -/
theorem taille_ist_endlich_belegt :
    betragKleiner (amp 3) (amp 16) = true ∧ betragKleiner (amp 3) (amp 1) = true := by
  decide

/-- Und der ehrliche Gegenpol: der Platzhalter bei k = 17 wuerde die
    Taille unterbieten. Wer `taille_bei_minus_fuenf` auf „alle k" liest,
    liest falsch. -/
theorem taille_gilt_nicht_fuer_platzhalter :
    betragKleiner (amp 3) (amp 17) = false := by decide

/-! ## Axiompruefung -/

#print axioms knoten_oder_bauch
#print axioms ein_bauch_zwischen_zwei_knoten
#print axioms genau_ein_bauch_dazwischen
#print axioms bauch_zeuge
#print axioms stellen_sind_ungerade_und_negativ
#print axioms stellen_bis_sechzehn
#print axioms tabellenstellen_sind_baeuche
#print axioms vorzeichen_alterniert
#print axioms nenner_positiv
#print axioms taille_bei_minus_fuenf
#print axioms faellt_bis_zur_taille
#print axioms waechst_nach_der_taille
#print axioms rueckkehr_bei_minus_dreizehn
#print axioms rueckkehr_nur_bei_sieben
#print axioms darueber_hinaus
#print axioms ende_der_tabelle_waechst_davon
#print axioms platzhalter_ist_kein_wert
#print axioms knoten_spiegelt_auf_ungerade
#print axioms bauch_spiegelt_auf_gerade
#print axioms spiegel_zweimal
#print axioms fixpunkt_nicht_ganz
#print axioms fixpunkt_eingeklemmt
#print axioms knoten_symmetrisch_nullstellen_nicht
#print axioms reichweite_der_tabelle
#print axioms taille_ist_endlich_belegt
#print axioms taille_gilt_nicht_fuer_platzhalter

/-
  GRENZEN DIESER DATEI — ehrlich

  1. `zeta(1-2k) = -B_2k/(2k)` ist ZITIERT (Euler 1749), nicht bewiesen.
     Die Tabelle `amp` ist Eingabe, kein Resultat. Bewiesen sind die
     BEZIEHUNGEN zwischen den Werten: Vorzeichen, Taille, Rueckkehr.
     Die Eingabe ist ausserhalb von Lean mit drei Verfahren nachgerechnet
     (Akiyama-Tanigawa, Binomialrekursion, sympy, dazu mpmath numerisch);
     eine Nachrechnung ist kein Beweis im Kern.
  2. Dass die trivialen Nullstellen bei -2, -4, -6, ... liegen, ist
     ebenfalls zitiert. Hier steht nur die Abwechslung gerade/ungerade.
  3. Die Tabelle reicht nach der Haertung bis k = 16 (s = -31). Dass die
     Amplitude ab der Taille IMMER waechst, ist weiterhin NICHT bewiesen
     — nur fuer diese sechzehn, Schritt fuer Schritt. Dass sie es auch
     weiter tut, folgt klassisch aus dem Wachstum von |B_2k|; das steht
     hier nicht.
  4. Ausserhalb k = 1..16 liefert `amp` den Platzhalter 0/1, der im
     Kreuzvergleich kleiner als die Taille ist. `taille_bei_minus_fuenf`
     ist deshalb ausdruecklich eine Aussage ueber den Tabellenbereich und
     nicht ueber alle k — `taille_gilt_nicht_fuer_platzhalter` haelt das
     als Satz fest, damit es keine stille Falle bleibt.
  5. „Stehende Welle" ist eine Deutung. Formalisiert ist: abwechselnd
     Nullstellen und nicht verschwindende Werte mit alternierendem
     Vorzeichen, und eine Spiegelung mit nicht-ganzem Fixpunkt.
  6. Von den NICHTTRIVIALEN Nullstellen steht in dieser Datei nichts.
     Die Verbindung zwischen beiden Familien — Robertos eigentliche
     These — ist hier NICHT hergestellt. Was hier steht, ist das eine
     Ende der Saite, exakt vermessen.
  7. Es kommt kein i vor, und es wird auch keins gebraucht. Das ist
     keine Leistung dieser Datei, sondern eine Folge davon, dass auf der
     reellen Achse gerechnet wird.
  8. `ein_bauch_zwischen_zwei_knoten` hatte bis 2026-10-25 eine Fassung
     mit `k : Nat` und einem Oder-Zweig `k = 0`; der Zweig war nur ein
     Ausweg um die Stelle 0, die nicht negativ ist. Die jetzige Fassung
     traegt die Voraussetzung `0 < m` offen und ist eine reine
     Konjunktion. Inhaltlich ist nichts dazugekommen ausser
     `genau_ein_bauch_dazwischen`, das das Wort „genau" belegt.
-/

end KnotenUndBaeuche
