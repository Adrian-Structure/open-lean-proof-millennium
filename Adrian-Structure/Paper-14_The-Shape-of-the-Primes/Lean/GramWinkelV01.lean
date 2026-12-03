import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace AdrianGramWinkel
/-- Degrees, not radians. -/
def slipDegrees (w : ℝ) := 90*w
def angleDegrees (w : ℝ) := 90*(1-w)
theorem angle_slip (w : ℝ) : angleDegrees w + slipDegrees w = 90 := by
  unfold angleDegrees slipDegrees; ring

theorem angle_from_weights (w₁ w₂ w₃ : ℝ) (h : w₁+w₂+w₃=1) :
    90*(w₁+w₂) = angleDegrees w₃ := by
  unfold angleDegrees; nlinarith

theorem norm_defect (w₁ w₂ w₃ : ℝ) (h : w₁+w₂+w₃=1) :
    1/2-(w₁^2+w₂^2+w₃^2) = w₃-3/2*w₃^2-1/2*(w₁-w₂)^2 := by
  have hw : w₂=1-w₁-w₃ := by linarith
  rw [hw]; ring

/-- The nontrivial Gram block; the other two axes are an identity block. -/
def gramBlock (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,c;c,1]
theorem gram_block_det (c : ℝ) : (gramBlock c).det = 1-c^2 := by
  simp [gramBlock, Matrix.det_fin_two]; ring

def gram (c : ℝ) : Matrix (Sum (Fin 2) (Fin 2)) (Sum (Fin 2) (Fin 2)) ℝ :=
  Matrix.fromBlocks (gramBlock c) 0 0 1

theorem gram_det (c : ℝ) : (gram c).det = 1-c^2 := by
  simp [gram, Matrix.det_fromBlocks_zero₂₁, gram_block_det]

theorem trig_defect (w : ℝ) :
    1-(Real.sin (Real.pi*w/2))^2 = (Real.cos (Real.pi*w/2))^2 := by
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*w/2)]

theorem weighted_gram_det (w : ℝ) :
    (gram (Real.sin (Real.pi*w/2))).det = (Real.cos (Real.pi*w/2))^2 := by
  rw [gram_det, trig_defect]

/-- Volume factor: absolute value is necessary without a sign assumption. -/
theorem volume_factor (w : ℝ) :
    Real.sqrt ((gram (Real.sin (Real.pi*w/2))).det) =
      |Real.cos (Real.pi*w/2)| := by
  rw [weighted_gram_det, Real.sqrt_sq_eq_abs]

theorem decimal_slip : slipDegrees (10050071484529/1000000000000000) =
    90450643360761/100000000000000 := by
  norm_num [slipDegrees]

#print axioms angle_slip
#print axioms angle_from_weights
#print axioms norm_defect
#print axioms gram_det
#print axioms weighted_gram_det
#print axioms volume_factor
#print axioms decimal_slip
end AdrianGramWinkel
