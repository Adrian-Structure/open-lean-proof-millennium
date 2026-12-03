/-
# TrommelHarfe.lean — Robertos Bild von Trommel und Harfe, übersetzt und geprüft

Das Bild (Roberto E. Adrian, 03.11.2026):
  Die Primzahlen trägt nicht die Kette p → nächste Primzahl (Principia ✱90, Ancestral),
  sondern die Potenzen p² (✱91, Potenz als freier Index) zusammen mit e^x = (e^x)'.
  Am Anfang ist die Trommel vollkommen plan (oder die Harfensaite gezupft, aber nicht
  gespannt); danach wird sie konvex, flach, konkav, und die Saite schwingt.

Übersetzung in die Riemann-Sprache, mit Klasse je Satz:
  bestätigt            — in dieser Datei ohne sorry bewiesen
  widerlegt            — Gegenteil bewiesen
  = RH                 — logisch gleichwertig zur Riemannschen Vermutung, NICHT bewiesen
  nicht formalisierbar — mit Mathlib derzeit nicht ausdrückbar
  zitiert              — Literaturaussage, nur als Kommentar

Aufbauend auf (EIGEN/LEAN auf der NAS, hier NICHT gedoppelt):
  * `Principia91.lean`               — ✱90 (Ancestral) = Summe der ✱91-Potenzen (`ancestral_eq_powers`)
  * `ExponentSigmaHalb.lean`         — q^(2p) = q^m ⇔ σ = p/m = ½ (diskrete Fassung von 3(a))
  * `LogAbleitungBruecke.lean`       — (xy)'/(xy) = x'/x + y'/y; Potenzen: Exponent wird Faktor
                                       (diskrete Fassung von 2)
  * `BlechtrommelVierKonstrukte.lean`— p schweigt zwischen p und p², schlägt bei p² zu (Teil 4)
  * `KartenwegZweiTrommeln.lean`     — p-Trommel und Sättiger-Trommel, Kellys Lemma

Kein sorry, kein admit, kein eigenes axiom, kein native_decide.
-/
import Mathlib

open Real

namespace TrommelHarfe

/-! ## 1. e^x ist Fixpunkt der Ableitung -/

/-- **Satz 1** — Klasse: bestätigt (Mathlib `Real.deriv_exp`). -/
theorem exp_fixpunkt : deriv Real.exp = Real.exp := Real.deriv_exp

/-! ## 2. x^s ist Eigenfunktion des Euler-Operators x·d/dx mit Eigenwert s

Multiplikative Fassung von Satz 1: x^s = e^{s·log x}, und x·d/dx ist d/d(log x). -/

/-- **Satz 2a** (reell) — Klasse: bestätigt. -/
theorem euler_eigen_real (s : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (fun y : ℝ => y ^ s) x = s * x ^ s := by
  rw [(Real.hasDerivAt_rpow_const (p := s) (Or.inl hx.ne')).deriv,
    Real.rpow_sub_one hx.ne']
  field_simp

/-- **Satz 2b** (komplex, `Complex.cpow`, reelle Basis x > 0) — Klasse: bestätigt. -/
theorem euler_eigen_complex (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * deriv (fun y : ℝ => (y : ℂ) ^ s) x = s * (x : ℂ) ^ s := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [(hasDerivAt_ofReal_cpow_const hx.ne' hs).deriv, Complex.cpow_sub _ _ hx0,
      Complex.cpow_one]
    field_simp

/-! ## 3. „Trommel plan" ⇔ σ = ½

Ein Term der expliziten Formel ist x^ρ, ρ = σ + iγ; sein Betrag ist x^σ (Satz 3d).
Relativ zur Amplitude √x = x^{1/2} ist die Trommel `rel σ x = x^σ / x^{1/2}`. -/

/-- Relative Amplitude (die Trommelhaut) zum Exponenten σ. -/
noncomputable def rel (σ x : ℝ) : ℝ := x ^ σ / x ^ (1 / 2 : ℝ)

lemma rel_eq (σ : ℝ) {x : ℝ} (hx : 0 < x) : rel σ x = x ^ (σ - 1 / 2) := by
  rw [rel, Real.rpow_sub hx]

/-- **Satz 3b-i** („konvex"): σ > ½ ⇒ streng wachsend auf (1, ∞) — Klasse: bestätigt. -/
theorem rel_wachsend {σ : ℝ} (h : 1 / 2 < σ) : StrictMonoOn (rel σ) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
  have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
  rw [rel_eq σ hx0, rel_eq σ hy0]
  exact Real.rpow_lt_rpow hx0.le hxy (by linarith)

/-- **Satz 3b-ii** („konkav"): σ < ½ ⇒ streng fallend auf (1, ∞) — Klasse: bestätigt. -/
theorem rel_fallend {σ : ℝ} (h : σ < 1 / 2) : StrictAntiOn (rel σ) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
  have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
  rw [rel_eq σ hx0, rel_eq σ hy0]
  exact Real.rpow_lt_rpow_of_neg hx0 hxy (by linarith)

/-- **Satz 3a** („plan"): konstant auf (1, ∞) ⇔ σ = ½ — Klasse: bestätigt. -/
theorem trommel_plan_iff (σ : ℝ) :
    (∀ x y : ℝ, 1 < x → 1 < y → rel σ x = rel σ y) ↔ σ = 1 / 2 := by
  constructor
  · intro hc
    have h2 : (1 : ℝ) < 2 := by norm_num
    have h3 : (1 : ℝ) < 3 := by norm_num
    have h23 : (2 : ℝ) < 3 := by norm_num
    rcases lt_trichotomy σ (1 / 2) with hlt | heq | hgt
    · exact absurd (hc 2 3 h2 h3) (rel_fallend hlt h2 h3 h23).ne'
    · exact heq
    · exact absurd (hc 2 3 h2 h3) (rel_wachsend hgt h2 h3 h23).ne
  · rintro rfl x y hx hy
    rw [rel_eq _ (lt_trans one_pos hx), rel_eq _ (lt_trans one_pos hy)]
    simp

/-- **Satz 3c** (Paarung ρ ↔ 1 − ρ̄ der Funktionalgleichung): die relativen Amplituden
von σ und 1 − σ multiplizieren sich zu 1 — Klasse: bestätigt. -/
theorem paar_produkt_eins (σ : ℝ) {x : ℝ} (hx : 0 < x) : rel σ x * rel (1 - σ) x = 1 := by
  rw [rel_eq σ hx, rel_eq (1 - σ) hx, ← Real.rpow_add hx,
    show σ - 1 / 2 + (1 - σ - 1 / 2) = 0 by ring, Real.rpow_zero]

/-- **Satz 3c'**: ist σ ≠ ½, so wächst ein Partner streng, der andere fällt streng;
nur σ = ½ hält beide flach (Satz 3a) — Klasse: bestätigt. -/
theorem paar_gegenlaeufig {σ : ℝ} (h : σ ≠ 1 / 2) :
    (StrictMonoOn (rel σ) (Set.Ioi 1) ∧ StrictAntiOn (rel (1 - σ)) (Set.Ioi 1)) ∨
    (StrictAntiOn (rel σ) (Set.Ioi 1) ∧ StrictMonoOn (rel (1 - σ)) (Set.Ioi 1)) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact Or.inr ⟨rel_fallend hlt, rel_wachsend (by linarith)⟩
  · exact Or.inl ⟨rel_wachsend hgt, rel_fallend (by linarith)⟩

/-- **Satz 3d** (Betrag): ‖x^ρ‖ = x^{Re ρ} für x > 0 — Klasse: bestätigt
(Mathlib `Complex.norm_cpow_eq_rpow_re_of_pos`). -/
theorem betrag_term {x : ℝ} (hx : 0 < x) (ρ : ℂ) : ‖(x : ℂ) ^ ρ‖ = x ^ ρ.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx ρ

/-- **Satz 3e** (3a + 3d zusammen): der Betrag des Terms x^ρ, relativ zu √x, ist auf (1, ∞)
genau dann konstant, wenn Re ρ = ½ — Klasse: bestätigt. -/
theorem term_plan_iff (ρ : ℂ) :
    (∀ x y : ℝ, 1 < x → 1 < y →
      ‖(x : ℂ) ^ ρ‖ / x ^ (1 / 2 : ℝ) = ‖(y : ℂ) ^ ρ‖ / y ^ (1 / 2 : ℝ)) ↔ ρ.re = 1 / 2 := by
  rw [← trommel_plan_iff]
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun hx =>
    imp_congr_right fun hy => ?_
  rw [betrag_term (lt_trans one_pos hx), betrag_term (lt_trans one_pos hy)]
  rfl

/-! ## 4. Primzahlquadrate leben auf der Skala √x

✱91: p² ist die zweite Potenz von „mal p" (Principia91.lean). Sie zählt bis x genau so viele
Primzahlen wie π bis √x.

Klasse „zitiert" (Riemann 1859; Edwards, *Riemann's Zeta Function*, Kap. 1): in
Riemanns Formel π(x) = Σ μ(n)/n · J(x^{1/n}) liefert der Anteil der Primzahlquadrate
(n = 2) den Term −½·Li(x^{1/2}). Das ist derselbe Exponent ½ wie bei der Nullstellenlage.
Hier NICHT formalisiert. -/

/-- **Satz 4a**: p·p ≤ n ⇔ p ≤ ⌊√n⌋ — Klasse: bestätigt (Mathlib `Nat.le_sqrt`). -/
theorem quadrat_le_iff (p n : ℕ) : p * p ≤ n ↔ p ≤ Nat.sqrt n := Nat.le_sqrt.symm

/-- **Satz 4b**: die Menge der Primzahlen mit p² ≤ n ist die Menge der Primzahlen ≤ ⌊√n⌋
— Klasse: bestätigt. -/
theorem quadrate_menge (n : ℕ) :
    (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p * p ≤ n) =
      (Finset.range (Nat.sqrt n + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_, hp, hpp⟩
    exact ⟨Nat.le_sqrt.mpr hpp, hp⟩
  · rintro ⟨hps, hp⟩
    have hpp : p * p ≤ n := Nat.le_sqrt.mp hps
    exact ⟨le_trans (Nat.le_mul_self p) hpp, hp, hpp⟩

/-- **Satz 4c**: #{p prim : p² ≤ n} = π(⌊√n⌋) — Klasse: bestätigt. -/
theorem quadrate_zaehlen (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p * p ≤ n)).card =
      Nat.primeCounting (Nat.sqrt n) := by
  rw [quadrate_menge, Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  rfl

/-- **Satz 4d** (Probe n = 100: 4, 9, 25, 49 — π(10) = 4) — Klasse: bestätigt (`decide +kernel`, Kernelauswertung, kein native_decide). -/
theorem probe_100 :
    ((Finset.range 101).filter (fun p => p.Prime ∧ p * p ≤ 100)).card = 4 ∧
      Nat.sqrt 100 = 10 ∧ Nat.primeCounting 10 = 4 :=
  ⟨by decide +kernel, (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm, by decide +kernel⟩

/-- **Satz 4e** (Probe n = 1000: π(31) = 11) — Klasse: bestätigt (aus Satz 4c; π(31) per `decide +kernel`). -/
theorem probe_1000 :
    ((Finset.range 1001).filter (fun p => p.Prime ∧ p * p ≤ 1000)).card = 11 ∧
      Nat.sqrt 1000 = 31 ∧ Nat.primeCounting 31 = 11 := by
  have hs : Nat.sqrt 1000 = 31 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have hp : Nat.primeCounting 31 = 11 := by decide +kernel
  -- die Zählung kommt aus Satz 4c, nicht aus einer zweiten Kernelauswertung
  exact ⟨by rw [quadrate_zaehlen, hs, hp], hs, hp⟩

/-! ## 5. Alle Trommeln plan — Klasse „= RH" -/

/-- Nichttriviale Nullstellen, genau in Mathlibs Abgrenzung (`RiemannHypothesis`):
ζ(s) = 0, s keine triviale Nullstelle −2(n+1), s ≠ 1. -/
def NichttrivialeNullstellen : Set ℂ :=
  {s | riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1}

/-- Alle Trommeln plan: jede nichttriviale Nullstelle hat Re ρ = ½.
Klasse: = RH. NICHT bewiesen, NICHT behauptet. -/
def AlleTrommelnPlan : Prop := ∀ ρ ∈ NichttrivialeNullstellen, ρ.re = 1 / 2

/-- **Satz 5** — reine Umformulierung (gleiche Nullstellenmenge wie in Mathlib).
Klasse: bestätigt (die Äquivalenz); die Aussage selbst bleibt Klasse „= RH". -/
theorem alleTrommelnPlan_iff_RH : AlleTrommelnPlan ↔ RiemannHypothesis := by
  constructor
  · intro h s hz hn h1
    exact h s ⟨hz, hn, h1⟩
  · rintro h ρ ⟨hz, hn, h1⟩
    exact h ρ hz hn h1

/-- **Satz 5'** (Brücke zu Teil 3): unter RH ist für JEDE nichttriviale Nullstelle der Term
x^ρ relativ zu √x plan auf (1, ∞). Klasse: bestätigt als Implikation (RH ⇒ …);
die Prämisse ist „= RH" und offen. -/
theorem RH_alle_terme_plan (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : ρ ∈ NichttrivialeNullstellen)
    (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    ‖(x : ℂ) ^ ρ‖ / x ^ (1 / 2 : ℝ) = ‖(y : ℂ) ^ ρ‖ / y ^ (1 / 2 : ℝ) :=
  (term_plan_iff ρ).mpr (alleTrommelnPlan_iff_RH.mpr hRH ρ hρ) x y hx hy

/-! Nicht formalisiert:
* Dass zu jeder nichttrivialen Nullstelle ρ auch 1 − ρ̄ eine ist (Funktionalgleichung +
  Spiegelung ζ(s̄) = conj ζ(s)) — die Paarung in 3c ist hier nur als Amplituden-Algebra
  bewiesen, nicht als Aussage über die Nullstellenmenge.
* Die explizite Formel selbst (von Mangoldt) und −½·Li(√x) in Riemanns π-Formel: zitiert.
* „Die Primzahlen sind ihre eigene Ableitung" hat außer Satz 1/2 keine feste Lesart:
  nicht formalisierbar ohne weitere Festlegung durch Roberto. -/

end TrommelHarfe

#print axioms TrommelHarfe.exp_fixpunkt
#print axioms TrommelHarfe.euler_eigen_real
#print axioms TrommelHarfe.euler_eigen_complex
#print axioms TrommelHarfe.rel_wachsend
#print axioms TrommelHarfe.rel_fallend
#print axioms TrommelHarfe.trommel_plan_iff
#print axioms TrommelHarfe.paar_produkt_eins
#print axioms TrommelHarfe.paar_gegenlaeufig
#print axioms TrommelHarfe.betrag_term
#print axioms TrommelHarfe.term_plan_iff
#print axioms TrommelHarfe.quadrat_le_iff
#print axioms TrommelHarfe.quadrate_menge
#print axioms TrommelHarfe.quadrate_zaehlen
#print axioms TrommelHarfe.probe_100
#print axioms TrommelHarfe.probe_1000
#print axioms TrommelHarfe.alleTrommelnPlan_iff_RH
#print axioms TrommelHarfe.RH_alle_terme_plan
