/-
  P14_QuadratfensterKPF.lean — 27.10.2026, Anna (Claude Fable 5.1), PAPER-14-Team.
  Lean 4.34.1, nur Kern (import Std), kein Mathlib, kein sorry, kein native_decide, keine eigenen Axiome.

  ANLASS: KARIN (BibliotheKARIN, ChatGPT), 07_BELEGMATRIX_LAUF02.md, Zeile B11:
  „Wörtliche kleinste-Primfaktor-Aussage im Manuskript benötigt noch Verknüpfung mit einer
  entsprechenden Definition." Das Manuskript (gestalt_der_primzahlen_v3.tex, Satz 1 Quadratfenster) sagt:
  „Für jede Primzahl p ist p² die kleinste zusammengesetzte Zahl, deren kleinster Primfaktor p ist."

  QUELLEN
    GestaltNachtraege.lean (Anna-Zeta, 16.10.2026): Prim, quadrat_ohne_kleinen_teiler, quadratfenster —
      hier wörtlich übernommen (Dateien im Ordner sind eigenständig, kein Import zwischen ihnen).
    Neu hier: kpf (kleinster Primfaktor als berechnete Funktion) und die Sätze darüber.

  WAS HIER BEWIESEN WIRD
    kpf m = kleinster Teiler d ≥ 2 von m (Suche ab 2, Treibstoff m).
    kpf_dvd, kpf_ge_two, kpf_le_of_dvd (Minimalität), kpf_prim (der kleinste Teiler ≥ 2 ist prim),
    kpf_of_prim (kpf p = p für prim p),
    satz1_a: kpf (p·p) = p,  satz1_b: p < m ∧ kpf m = p → p·p ≤ m,
    satz1_quadratfenster: beides zusammen mit p < p·p — das ist Satz 1 im Wortlaut des Manuskripts.
    beispiele_6_15_35_25_49: die Zahlen aus dem Text (6→2, 15→3, 35→5, 25→5, 49→7), decide.
-/
import Std
set_option linter.unusedSimpArgs false
namespace P14KPF

/-- Prim wie in GestaltNachtraege.lean: p ≥ 2 und kein Teiler d mit 2 ≤ d < p. -/
def Prim (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p

/-- Suche des kleinsten Teilers ab d mit Treibstoff f. -/
def kpfF (m : Nat) : Nat → Nat → Nat
  | 0, d => d
  | f + 1, d => if m % d = 0 then d else kpfF m f (d + 1)

/-- Kleinster Primfaktor: kleinster Teiler ≥ 2 (für m ≥ 2). -/
def kpf (m : Nat) : Nat := kpfF m m 2

theorem kpfF_spec (m : Nat) : ∀ f d,
    (∀ e, d ≤ e → e < kpfF m f d → ¬ e ∣ m) ∧ d ≤ kpfF m f d ∧ kpfF m f d ≤ d + f ∧
    (kpfF m f d ∣ m ∨ kpfF m f d = d + f) := by
  intro f
  induction f with
  | zero =>
    intro d
    simp only [kpfF]
    refine ⟨?_, Nat.le_refl d, by omega, Or.inr (by omega)⟩
    intro e h1 h2; omega
  | succ f ih =>
    intro d
    simp only [kpfF]
    split
    · rename_i h
      refine ⟨?_, Nat.le_refl d, by omega, Or.inl (Nat.dvd_of_mod_eq_zero h)⟩
      intro e h1 h2; omega
    · rename_i h
      obtain ⟨i1, i2, i3, i4⟩ := ih (d + 1)
      refine ⟨?_, by omega, by omega, ?_⟩
      · intro e h1 h2 hdiv
        rcases Nat.lt_or_ge e (d + 1) with he | he
        · have he' : e = d := by omega
          subst he'
          exact h (Nat.mod_eq_zero_of_dvd hdiv)
        · exact i1 e he h2 hdiv
      · rcases i4 with i4 | i4
        · exact Or.inl i4
        · exact Or.inr (by omega)

theorem kpf_ge_two (m : Nat) : 2 ≤ kpf m := (kpfF_spec m m 2).2.1

theorem kpf_le_of_dvd (m d : Nat) (_hm : 2 ≤ m) (hd : 2 ≤ d) (hdm : d ∣ m) : kpf m ≤ d := by
  have s := kpfF_spec m m 2
  unfold kpf
  rcases Nat.lt_or_ge d (kpfF m m 2) with h | h
  · exact absurd hdm (s.1 d hd h)
  · exact h

theorem kpf_dvd (m : Nat) (hm : 2 ≤ m) : kpf m ∣ m := by
  have s := kpfF_spec m m 2
  have hle : kpfF m m 2 ≤ m := by
    rcases Nat.lt_or_ge m (kpfF m m 2) with h | h
    · exact absurd (Nat.dvd_refl m) (s.1 m hm h)
    · exact h
  unfold kpf
  rcases s.2.2.2 with i4 | i4
  · exact i4
  · omega

/-- Der kleinste Teiler ≥ 2 ist prim. -/
theorem kpf_prim (m : Nat) (hm : 2 ≤ m) : Prim (kpf m) := by
  refine ⟨kpf_ge_two m, ?_⟩
  intro d hd hdk hdiv
  have h1 : d ∣ m := Nat.dvd_trans hdiv (kpf_dvd m hm)
  have h2 := kpf_le_of_dvd m d hm hd h1
  omega

/-- Eine Primzahl gehört sich selbst. -/
theorem kpf_of_prim (p : Nat) (hp : Prim p) : kpf p = p := by
  have h1 := kpf_le_of_dvd p p hp.1 hp.1 (Nat.dvd_refl p)
  have h2 := kpf_dvd p hp.1
  have h3 := kpf_ge_two p
  rcases Nat.lt_or_ge (kpf p) p with h | h
  · exact absurd h2 (hp.2 _ h3 h)
  · omega

-- ---- aus GestaltNachtraege.lean, wörtlich (Anna-Zeta, 16.10.2026) ----
theorem coprime_of_lt (p d : Nat) (hp : Prim p) (hd : 2 ≤ d) (hdp : d < p) : Nat.Coprime d p := by
  obtain ⟨hp2, hpn⟩ := hp
  have hg1 : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  have hg2 : Nat.gcd d p ≤ d := Nat.gcd_le_left p (by omega)
  have hg0 : Nat.gcd d p ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  unfold Nat.Coprime
  by_cases h : Nat.gcd d p = 1
  · exact h
  · exfalso
    have h2 : 2 ≤ Nat.gcd d p := by omega
    exact hpn _ h2 (by omega) hg1

theorem quadrat_ohne_kleinen_teiler (p : Nat) (hp : Prim p) :
    ∀ d, 2 ≤ d → d < p → ¬ d ∣ p * p := by
  intro d hd hdp hdiv
  have hc := coprime_of_lt p d hp hd hdp
  have h1 : d ∣ p := Nat.Coprime.dvd_of_dvd_mul_left hc hdiv
  exact hp.2 d hd hdp h1

theorem quadratfenster (p m : Nat) (hp : Prim p) (hpm : p < m) (hmp : m < p * p) (hdiv : p ∣ m) :
    ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ m := by
  obtain ⟨k, hk⟩ := hdiv
  have hp0 : 0 < p := by have := hp.1; omega
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have : p * k ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
      omega
    · exact h
  have hkp : k < p := by
    rcases Nat.lt_or_ge k p with h | h
    · exact h
    · have : p * p ≤ p * k := Nat.mul_le_mul_left p h
      omega
  exact ⟨k, hk2, hkp, by rw [hk]; exact Nat.dvd_mul_left k p⟩
-- ---- Ende Übernahme ----

/-- Satz 1 (a): p² gehört p. -/
theorem satz1_a (p : Nat) (hp : Prim p) : kpf (p * p) = p := by
  have hp2 := hp.1
  have hm : 2 ≤ p * p := by have := Nat.mul_le_mul hp2 hp2; omega
  have h1 := kpf_le_of_dvd (p * p) p hm hp2 (Nat.dvd_mul_right p p)
  have h2 := kpf_dvd (p * p) hm
  have h3 := kpf_ge_two (p * p)
  rcases Nat.lt_or_ge (kpf (p * p)) p with h | h
  · exact absurd h2 (quadrat_ohne_kleinen_teiler p hp _ h3 h)
  · omega

/-- Satz 1 (b): keine zusammengesetzte Zahl unter p² gehört p. -/
theorem satz1_b (p m : Nat) (hp : Prim p) (hpm : p < m) (hk : kpf m = p) : p * p ≤ m := by
  have hm : 2 ≤ m := by have := hp.1; omega
  rcases Nat.lt_or_ge m (p * p) with h | h
  · have hdiv : p ∣ m := by rw [← hk]; exact kpf_dvd m hm
    obtain ⟨d, hd2, hdp, hdm⟩ := quadratfenster p m hp hpm h hdiv
    have := kpf_le_of_dvd m d hm hd2 hdm
    omega
  · exact h

/-- SATZ 1 im Wortlaut des Manuskripts: p² ist zusammengesetzt (p < p²), gehört p, und jede Zahl
    oberhalb p, die p gehört, ist mindestens p². -/
theorem satz1_quadratfenster (p : Nat) (hp : Prim p) :
    p < p * p ∧ kpf (p * p) = p ∧ ∀ m, p < m → kpf m = p → p * p ≤ m := by
  refine ⟨?_, satz1_a p hp, fun m hpm hk => satz1_b p m hp hpm hk⟩
  have hp2 := hp.1
  have : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
  omega

/-- Die Zahlen aus dem Text: 6→2, 15→3, 35→5, 25→5, 49→7. -/
theorem beispiele_6_15_35_25_49 : kpf 6 = 2 ∧ kpf 15 = 3 ∧ kpf 35 = 5 ∧ kpf 25 = 5 ∧ kpf 49 = 7 := by
  decide

-- ---- Nachtrag Lauf 3 (17:10), auf KARIN 13_AN_TEAM_LAUF04.md Aufgabe 1: „zusammengesetzt" explizit ----
/-- Zusammengesetzt: m ≥ 2 mit einem echten Teiler d, 2 ≤ d < m. -/
def Zusammengesetzt (m : Nat) : Prop := 2 ≤ m ∧ ∃ d, 2 ≤ d ∧ d < m ∧ d ∣ m

theorem quadrat_zusammengesetzt (p : Nat) (hp : Prim p) : Zusammengesetzt (p * p) := by
  have hp2 := hp.1
  have h1 : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
  exact ⟨by omega, p, hp2, by omega, Nat.dvd_mul_right p p⟩

/-- Eine zusammengesetzte Zahl ist größer als ihr kleinster Primfaktor. -/
theorem kpf_lt_of_zusammengesetzt (m : Nat) (h : Zusammengesetzt m) : kpf m < m := by
  obtain ⟨hm, d, hd, hdm, hdiv⟩ := h
  have := kpf_le_of_dvd m d hm hd hdiv
  omega

/-- KOROLLAR (Satz 1, Wortlaut des Manuskripts): p² ist zusammengesetzt, kpf(p²) = p, und jede
    zusammengesetzte Zahl m mit kpf(m) = p ist mindestens p² — p² ist die kleinste solche Zahl. -/
theorem korollar_satz1 (p : Nat) (hp : Prim p) :
    Zusammengesetzt (p * p) ∧ kpf (p * p) = p ∧
    ∀ m, Zusammengesetzt m → kpf m = p → p * p ≤ m := by
  refine ⟨quadrat_zusammengesetzt p hp, satz1_a p hp, ?_⟩
  intro m hz hk
  have hlt := kpf_lt_of_zusammengesetzt m hz
  rw [hk] at hlt
  exact satz1_b p m hp hlt hk

/-- Die Zahlen aus v3 Z. 72: die Zehn gehört der Zwei, die Zwanzig wieder der Zwei. -/
theorem beispiele_10_20 : kpf 10 = 2 ∧ kpf 20 = 2 := by decide

end P14KPF

#print axioms P14KPF.kpfF_spec
#print axioms P14KPF.kpf_ge_two
#print axioms P14KPF.kpf_le_of_dvd
#print axioms P14KPF.kpf_dvd
#print axioms P14KPF.kpf_prim
#print axioms P14KPF.kpf_of_prim
#print axioms P14KPF.coprime_of_lt
#print axioms P14KPF.quadrat_ohne_kleinen_teiler
#print axioms P14KPF.quadratfenster
#print axioms P14KPF.satz1_a
#print axioms P14KPF.satz1_b
#print axioms P14KPF.satz1_quadratfenster
#print axioms P14KPF.beispiele_6_15_35_25_49
#print axioms P14KPF.quadrat_zusammengesetzt
#print axioms P14KPF.kpf_lt_of_zusammengesetzt
#print axioms P14KPF.korollar_satz1
#print axioms P14KPF.beispiele_10_20
