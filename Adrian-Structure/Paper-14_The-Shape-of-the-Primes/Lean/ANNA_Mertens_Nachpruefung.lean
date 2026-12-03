-- Anna, 24.10.2026: wortgleiche Kopie von LEAN/mathlib_browser_claude/Lean_Mertens.lean (Browser-Claude, 13.10.), nur die Importzeile gezielt statt "import Mathlib". Nachprüfung auf Robertos Rechner.
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Die Fensteridentität für die Mertens-Funktion

    M(x) = ∑_{x/2 < n ≤ x, n ungerade} μ(n)      für jedes x.

Der Beweis ist zwei Zeilen:
* für ungerades m ist μ(2m) = μ(2)·μ(m) = −μ(m), weil 2 und m teilerfremd sind;
* für gerades m ist 4 ∣ 2m, also μ(2m) = 0.

Damit hebt die gerade Hälfte der Summe genau die ungerade Hälfte bis x/2 weg,
und übrig bleibt das Fenster (x/2, x].

Das ist der Teil von Schritt 5 der Kette, der ohne Topologie auskommt.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Adrian

/-- Die Summe von μ über die ungeraden n in [1, y]. -/
def Sodd (y : ℕ) : ℤ := ∑ n ∈ (Icc 1 y).filter (fun n => ¬ 2 ∣ n), μ n

/-- μ(2m) = −μ(m) für ungerades m. -/
theorem moebius_two_mul_odd (m : ℕ) (hm : ¬ 2 ∣ m) : μ (2 * m) = - μ m := by
  have hcop : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop]
  simp [moebius_apply_prime Nat.prime_two]

/-- μ(2m) = 0 für gerades m, denn dann ist 4 ∣ 2m. -/
theorem moebius_two_mul_even (m : ℕ) (hm : 2 ∣ m) : μ (2 * m) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  apply moebius_eq_zero_of_not_squarefree
  intro hsq
  have h4 : (2:ℕ) * 2 ∣ 2 * (2 * k) := ⟨k, by ring⟩
  have := hsq 2 h4
  simp [Nat.isUnit_iff] at this

/-- Die geraden Zahlen in [1, x] sind genau die 2m mit m in [1, x/2]. -/
theorem even_set (x : ℕ) :
    (Icc 1 x).filter (fun n => 2 ∣ n) = (Icc 1 (x / 2)).image (fun m => 2 * m) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    refine ⟨k, ⟨by omega, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    have h : 2 * m ≤ x := by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hm2
      omega
    exact ⟨⟨by omega, h⟩, ⟨m, rfl⟩⟩

/-- **Die Fensteridentität.** -/
theorem mertens_window (x : ℕ) :
    (∑ n ∈ Icc 1 x, μ n) = Sodd x - Sodd (x / 2) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
      (Icc 1 x) (fun n => 2 ∣ n) (fun n => (μ n : ℤ))
  have heven : (∑ n ∈ (Icc 1 x).filter (fun n => 2 ∣ n), μ n)
      = ∑ m ∈ Icc 1 (x / 2), μ (2 * m) := by
    rw [even_set, Finset.sum_image]
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hval : (∑ m ∈ Icc 1 (x / 2), μ (2 * m)) = - Sodd (x / 2) := by
    have hpt : ∀ m ∈ Icc 1 (x / 2), (μ (2 * m) : ℤ)
        = if ¬ 2 ∣ m then - μ m else 0 := by
      intro m _
      by_cases h : 2 ∣ m
      · simp [h, moebius_two_mul_even m h]
      · simp [h, moebius_two_mul_odd m h]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Sodd, Finset.sum_neg_distrib]
  rw [← hsplit, heven, hval]
  simp only [Sodd]
  ring

/-- Das Fenster ist wirklich (x/2, x]. -/
theorem window_sdiff (x : ℕ) :
    ((Icc 1 x).filter (fun n => ¬ 2 ∣ n)) \ ((Icc 1 (x / 2)).filter (fun n => ¬ 2 ∣ n))
      = (Icc (x / 2 + 1) x).filter (fun n => ¬ 2 ∣ n) := by
  ext n
  simp only [mem_sdiff, mem_filter, mem_Icc, not_and, not_le]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hodd⟩, hns⟩
    exact ⟨⟨by by_contra hc; exact absurd hodd (by simpa using hns (by omega) (by omega)), h2⟩, hodd⟩
  · rintro ⟨⟨h1, h2⟩, hodd⟩
    exact ⟨⟨⟨by omega, h2⟩, hodd⟩, by intro h _; omega⟩

/-- **M(x) ist die Summe von μ über das ungerade Fenster (x/2, x].** -/
theorem mertens_window_explicit (x : ℕ) :
    (∑ n ∈ Icc 1 x, μ n)
      = ∑ n ∈ (Icc (x / 2 + 1) x).filter (fun n => ¬ 2 ∣ n), μ n := by
  classical
  have hsub : ((Icc 1 (x / 2)).filter (fun n => ¬ 2 ∣ n))
      ⊆ ((Icc 1 x).filter (fun n => ¬ 2 ∣ n)) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have := Finset.sum_sdiff (f := fun n => (μ n : ℤ)) hsub
  rw [mertens_window, Sodd, Sodd, ← this, window_sdiff]
  ring

end Adrian

#print axioms Adrian.moebius_two_mul_odd
#print axioms Adrian.moebius_two_mul_even
#print axioms Adrian.even_set
#print axioms Adrian.mertens_window
#print axioms Adrian.mertens_window_explicit
