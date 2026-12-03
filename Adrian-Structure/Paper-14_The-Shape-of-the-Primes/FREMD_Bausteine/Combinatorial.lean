import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

namespace Oleksik
/-- Finite monomial supports; coordinates are zero-based. -/
abbrev Supports (n m : ℕ) := Fin m → Finset (Fin n → ℕ)
def hits {n m} (A : Supports n m) (I : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => ∃ a ∈ A j, ∀ i, i ∉ I → a i = 0).card
def condition {n m} (A : Supports n m) (k : ℕ) : Prop :=
  ∀ I : Finset (Fin n), I.card ≤ k + hits A I
def dimension {n m} (A : Supports n m) : ℕ :=
  Finset.univ.sup fun I : Finset (Fin n) => I.card - hits A I

theorem dimension_le_iff {n m} (A : Supports n m) (k : ℕ) :
    dimension A ≤ k ↔ condition A k := by
  simp only [dimension, Finset.sup_le_iff, Finset.mem_univ, forall_const, condition]
  constructor <;> intro h I <;> have := h I <;> omega

theorem condition_mono {n m} (A : Supports n m) {k l : ℕ}
    (h : condition A k) (hkl : k ≤ l) : condition A l := by
  intro I
  have := h I
  omega

theorem condition_dimension {n m} (A : Supports n m) : condition A (dimension A) :=
  (dimension_le_iff A _).mp le_rfl

theorem dimension_minimal {n m} (A : Supports n m) {k : ℕ}
    (h : condition A k) : dimension A ≤ k := (dimension_le_iff A k).mpr h

theorem dimension_zero_iff {n m} (A : Supports n m) :
    dimension A = 0 ↔ condition A 0 := by
  rw [← dimension_le_iff]; omega

theorem dimension_succ_iff {n m} (A : Supports n m) (k : ℕ) :
    dimension A = k+1 ↔ condition A (k+1) ∧ ¬condition A k := by
  rw [← dimension_le_iff, ← dimension_le_iff]; omega

theorem dimension_bound {n m} (A : Supports n m) : dimension A ≤ n := by
  apply (dimension_le_iff A n).mpr
  intro I
  have h : I.card ≤ n := by simpa using Finset.card_le_univ I
  omega

theorem same_hits_same_dimension {n m r} (A : Supports n m) (B : Supports n r)
    (h : ∀ I, hits A I = hits B I) : dimension A = dimension B := by
  unfold dimension
  simp only [h]

theorem more_hits_smaller_dimension {n m r} (A : Supports n m) (B : Supports n r)
    (h : ∀ I, hits A I ≤ hits B I) : dimension B ≤ dimension A := by
  apply (dimension_le_iff B _).mpr
  intro I
  have := condition_dimension A I
  have := h I
  omega

def example1 : Supports 3 3 := ![{![1,0,0]}, {![0,1,0]}, {![0,0,1]}]
def example2 : Supports 3 3 := ![{![1,0,0], ![0,1,1]}, {![0,1,0], ![1,0,1]}, {![1,1,0]}]
def example3 : Supports 4 4 :=
  ![{![0,1,1,0], ![0,1,0,1]}, {![1,0,1,0], ![1,0,0,1]},
    {![1,1,0,0], ![0,0,0,1]}, {![1,1,0,0], ![0,0,1,0]}]
def example4g : Supports 3 3 := ![{![1,2,0]}, {![2,1,0], ![0,3,0]}, {![0,0,3]}]
set_option maxRecDepth 10000 in
theorem example1_dim : dimension example1 = 0 := by decide
set_option maxRecDepth 10000 in
theorem example2_dim : dimension example2 = 1 := by decide
set_option maxRecDepth 10000 in
theorem example3_dim : dimension example3 = 1 := by decide
set_option maxRecDepth 10000 in
theorem example4g_dim : dimension example4g = 1 := by decide

/-- The final combinatorial implication in Lemma 1, second case. -/
theorem empty_plane_obstruction {n m} (A : Supports n m) (I : Finset (Fin n))
    (h : hits A I = 0) (hk : k < I.card) : ¬condition A k := by
  intro hc
  have := hc I
  omega

/-- Adding dominated monomials does not change coordinate-plane incidence. -/
theorem dominated_support_same_hits {n m} (A B : Supports n m)
    (hab : ∀ j, A j ⊆ B j)
    (hba : ∀ j b, b ∈ B j → ∃ a ∈ A j, ∀ i, a i ≤ b i) :
    ∀ I, hits A I = hits B I := by
  intro I
  unfold hits
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · rintro ⟨a,ha,hzero⟩
    exact ⟨a,hab j ha,hzero⟩
  · rintro ⟨b,hb,hzero⟩
    obtain ⟨a,ha,hle⟩ := hba j b hb
    refine ⟨a,ha,?_⟩
    intro i hi
    have := hle i
    have := hzero i hi
    omega

def example4f : Supports 3 3 :=
  ![{![1,2,0], ![1,3,0], ![2,2,0], ![1,2,4]},
    {![2,1,0], ![0,3,0], ![2,2,0], ![3,1,0], ![0,3,2], ![0,3,4], ![2,1,4]},
    {![0,0,3], ![0,4,1], ![0,4,3], ![2,2,3]}]
set_option maxRecDepth 10000 in
theorem example4f_dim : dimension example4f = 1 := by decide
set_option maxRecDepth 10000 in
theorem example4_same_incidence : ∀ I, hits example4g I = hits example4f I := by decide

/-- First case of Lemma 1: three coordinates and at most one hit. -/
theorem lemma1_first_obstruction {n m} (A : Supports n m) (I : Finset (Fin n))
    (hcard : I.card = 3) (hhit : hits A I ≤ 1) : ¬condition A 1 := by
  intro h
  have := h I
  omega

/-- Second case of Lemma 1: two coordinates and no hits. -/
theorem lemma1_second_obstruction {n m} (A : Supports n m) (I : Finset (Fin n))
    (hcard : I.card = 2) (hhit : hits A I = 0) : ¬condition A 1 := by
  exact empty_plane_obstruction A I hhit (by omega)

/-- A derivative of a monomial in (X_a,X_b)^2 still vanishes on X_a=X_b=0.
This is the exponent-level core, without analytic factorization hypotheses. -/
theorem quadratic_ideal_derivative (u v : ℕ) (h : 2 ≤ u+v) :
    1 ≤ (u-1)+v ∧ 1 ≤ u+(v-1) ∧ 1 ≤ u+v := by omega
end Oleksik


#print axioms Oleksik.dimension_le_iff
#print axioms Oleksik.condition_mono
#print axioms Oleksik.condition_dimension
#print axioms Oleksik.dimension_minimal
#print axioms Oleksik.dimension_zero_iff
#print axioms Oleksik.dimension_succ_iff
#print axioms Oleksik.dimension_bound
#print axioms Oleksik.same_hits_same_dimension
#print axioms Oleksik.more_hits_smaller_dimension
#print axioms Oleksik.example1_dim
#print axioms Oleksik.example2_dim
#print axioms Oleksik.example3_dim
#print axioms Oleksik.example4g_dim
#print axioms Oleksik.empty_plane_obstruction
#print axioms Oleksik.dominated_support_same_hits
#print axioms Oleksik.example4f_dim
#print axioms Oleksik.example4_same_incidence
#print axioms Oleksik.lemma1_first_obstruction
#print axioms Oleksik.lemma1_second_obstruction
#print axioms Oleksik.quadratic_ideal_derivative
