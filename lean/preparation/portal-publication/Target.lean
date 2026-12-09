import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Operations
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial (X)

/-- A real polynomial functional whose value at 1 is 1. -/
abbrev ChammamCauchyAttainment.Functional := {w : Polynomial ℝ →ₗ[ℝ] ℝ // w 1 = 1}

open ChammamCauchyAttainment

/-- The raw moment of order n. -/
noncomputable def ChammamCauchyAttainment.moment (w : Functional) (n : ℕ) : ℝ :=
  w.val (X ^ n)

/-- The ordinary formal moment series, with the raw moments as coefficients. -/
noncomputable def ChammamCauchyAttainment.series (w : Functional) : PowerSeries ℝ :=
  PowerSeries.mk (moment w)

private theorem chammamSeriesNormalized (w : Functional) :
    (series w).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, series, PowerSeries.coeff_mk, moment, pow_zero]
  exact w.property

/-- Evaluation at a real point. -/
noncomputable def ChammamCauchyAttainment.dirac (c : ℝ) : Functional := by
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := Polynomial.eval c
      map_add' := fun p q => by simp
      map_smul' := fun a p => by simp [Polynomial.smul_eq_C_mul] }
  exact ⟨L, by simp [L]⟩

private noncomputable def chammamOfSeries (f : PowerSeries ℝ) (hf : f.constantCoeff = 1) : Functional := by
  let L := (Polynomial.basisMonomials ℝ).constr ℝ (fun n => PowerSeries.coeff n f)
  refine ⟨L, ?_⟩
  have h := (Polynomial.basisMonomials ℝ).constr_basis ℝ
    (fun n => PowerSeries.coeff n f) 0
  simpa [L, Polynomial.coe_basisMonomials, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    using h

private theorem chammamScaledLogConstantCoeff (w : Functional) (s : ℝ) :
    (s • PowerSeries.logOf (series w)).constantCoeff = 0 := by
  rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_logOf (chammamSeriesNormalized w),
    smul_zero]

/-- Arbitrary real Cauchy powers, by formal substitution in the exponential series. -/
noncomputable def ChammamCauchyAttainment.cauchyPower (w : Functional) (s : ℝ) : Functional :=
  chammamOfSeries ((PowerSeries.exp ℝ).subst (s • PowerSeries.logOf (series w))) (by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (chammamScaledLogConstantCoeff w s),
      PowerSeries.constantCoeff_exp, map_one])

/-- Positivity on every real polynomial square. -/
def ChammamCauchyAttainment.Positive (w : Functional) : Prop :=
  ∀ p : Polynomial ℝ, 0 ≤ w.val (p ^ 2)

/-- The nonnegative, real exponents at which the Cauchy powers are positive. -/
def ChammamCauchyAttainment.Ip (w : Functional) : Set ℝ :=
  {s | 0 ≤ s ∧ Positive (cauchyPower w s)}

/-- The supremum of the nonnegative real positive exponents, allowing an infinite index. -/
noncomputable def ChammamCauchyAttainment.J (w : Functional) : EReal :=
  sSup ((fun s : ℝ => (s : EReal)) '' Ip w)

/-- The printed bound in the nonzero-mean branch. -/
noncomputable def ChammamCauchyAttainment.bound1 (w : Functional) : ℝ :=
  2 * moment w 2 / moment w 1 ^ 2 - 1

/-- The printed bound in the zero-mean, positive second moment branch. -/
noncomputable def ChammamCauchyAttainment.bound2 (w : Functional) : ℝ :=
  2 * moment w 4 / moment w 2 ^ 2 - 1 - 2 * moment w 3 ^ 2 / moment w 2 ^ 3

private noncomputable def rootPlus (a b : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4 * b)) / 2
private noncomputable def rootMinus (a b : ℝ) : ℝ := (a - Real.sqrt (a ^ 2 + 4 * b)) / 2

private noncomputable def weightPlus (a b : ℝ) : ℝ := -rootMinus a b / (rootPlus a b - rootMinus a b)
private noncomputable def weightMinus (a b : ℝ) : ℝ := rootPlus a b / (rootPlus a b - rootMinus a b)

private theorem chammamWeightsSum (a : ℝ) {b : ℝ} (hb : 0 < b) :
    weightPlus a b + weightMinus a b = 1 := by
  have hdiscr : 0 < a ^ 2 + 4 * b := by positivity
  have hd : 0 < rootPlus a b - rootMinus a b := by
    unfold rootPlus rootMinus
    linarith [Real.sqrt_pos.2 hdiscr]
  unfold weightPlus weightMinus
  rw [← add_div, div_eq_iff hd.ne']
  ring

/-- The mean-zero, normalized positive functional at the two roots of `X² - aX - b`. -/
noncomputable def ChammamCauchyAttainment.twoPoint (a b : ℝ) (hb : 0 < b) : Functional :=
  ⟨weightPlus a b • (dirac (rootPlus a b)).val +
    weightMinus a b • (dirac (rootMinus a b)).val, by
      change weightPlus a b * (dirac (rootPlus a b)).val 1 +
        weightMinus a b * (dirac (rootMinus a b)).val 1 = 1
      rw [(dirac (rootPlus a b)).property, (dirac (rootMinus a b)).property, mul_one, mul_one]
      exact chammamWeightsSum a hb⟩

/-- Chammam, Question 7.5, for the two moment bounds in Theorem 3.1. -/
def wishpool_target_prop : Prop :=
  ∀ w : Functional,
    (moment w 1 ≠ 0 →
      (J w = (bound1 w : EReal) ↔ bound1 w = 0 ∨
        (0 < bound1 w ∧ w = cauchyPower (dirac (bound1 w * moment w 1)) (bound1 w)⁻¹))) ∧
    (moment w 1 = 0 → ∀ h₂ : 0 < moment w 2,
      (J w = (bound2 w : EReal) ↔ bound2 w = 0 ∨
        ∃ hB : 0 < bound2 w, w = cauchyPower
          (twoPoint (moment w 3 / moment w 2) (bound2 w * moment w 2) (mul_pos hB h₂))
          (bound2 w)⁻¹))
