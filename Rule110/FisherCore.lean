import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace Proof_ModernInformationGeometry

open BigOperators Real Matrix

/-- The parameter space of a finite-dimensional statistical model. -/
abbrev ParamSpace (n : ℕ) := Fin n → ℝ

/-- A positive differentiable probability model on a finite sample space. -/
structure StatisticalManifold (n m : ℕ) where
  density : ParamSpace n → Fin m → ℝ
  density_pos : ∀ θ i, density θ i > 0
  sums_to_one : ∀ θ, ∑ i : Fin m, density θ i = 1
  differentiable : ∀ i, Differentiable ℝ (fun θ => density θ i)
  partialDifferentiable : ∀ θ i j,
    DifferentiableAt ℝ (fun t : ℝ => density (Function.update θ j t) i) (θ j)

noncomputable def score (M : StatisticalManifold n m) (θ : ParamSpace n)
    (i : Fin m) (j : Fin n) : ℝ :=
  deriv (fun t : ℝ => Real.log (M.density (Function.update θ j t) i)) (θ j)

noncomputable def fisherInformation (M : StatisticalManifold n m) (θ : ParamSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k => ∑ i : Fin m, M.density θ i * score M θ i j * score M θ i k

def variance {m : ℕ} (p : Fin m → ℝ) (X : Fin m → ℝ) : ℝ :=
  ∑ i, p i * (X i - ∑ j, p j * X j) ^ 2

def covariance {m : ℕ} (p : Fin m → ℝ) (X Y : Fin m → ℝ) : ℝ :=
  ∑ i, p i * (X i - ∑ j, p j * X j) * (Y i - ∑ j, p j * Y j)

lemma deriv_finset_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    deriv (fun t => ∑ i : ι, f i t) x = ∑ i : ι, deriv (f i) x := by
  have h1 : ∀ i, HasDerivAt (f i) (deriv (f i) x) x := fun i => (h i).hasDerivAt
  have h2 : HasDerivAt (fun t => ∑ i, f i t) (∑ i, deriv (f i) x) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact h1 i
  exact h2.deriv

lemma fisher_quadratic_form {n m : ℕ} (M : StatisticalManifold n m)
    (θ : ParamSpace n) (v : Fin n → ℝ) :
    dotProduct v (fisherInformation M θ *ᵥ v) =
      ∑ i : Fin m, M.density θ i * (∑ j : Fin n, v j * score M θ i j) ^ 2 := by
  simp only [fisherInformation, Matrix.mulVec, dotProduct]
  calc
    ∑ k, v k * (∑ j, (∑ i, M.density θ i * score M θ i k * score M θ i j) * v j) =
        ∑ k, ∑ j, ∑ i,
          v k * M.density θ i * score M θ i k * score M θ i j * v j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ k, ∑ i, ∑ j,
          v k * M.density θ i * score M θ i k * score M θ i j * v j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, ∑ j,
          v k * M.density θ i * score M θ i k * score M θ i j * v j := by
      rw [Finset.sum_comm]
    _ = ∑ i, M.density θ i * (∑ j, v j * score M θ i j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

lemma cauchy_schwarz_weighted {n : ℕ} (w a b : Fin n → ℝ) (hw : ∀ i, w i ≥ 0) :
    (∑ i, w i * a i * b i) ^ 2 ≤
      (∑ i, w i * a i ^ 2) * (∑ i, w i * b i ^ 2) := by
  let a' := fun i => Real.sqrt (w i) * a i
  let b' := fun i => Real.sqrt (w i) * b i
  have h1 : ∑ i, w i * a i * b i = ∑ i, a' i * b' i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a', b']
    calc
      w i * a i * b i = (Real.sqrt (w i)) ^ 2 * a i * b i := by
        rw [Real.sq_sqrt (hw i)]
      _ = _ := by ring
  have h2 : (∑ i, a' i * b' i) ^ 2 ≤ (∑ i, a' i ^ 2) * (∑ i, b' i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a' b'
  have h3 : ∑ i, a' i ^ 2 = ∑ i, w i * a i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [a', mul_pow, Real.sq_sqrt (hw i)]
  have h4 : ∑ i, b' i ^ 2 = ∑ i, w i * b i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [b', mul_pow, Real.sq_sqrt (hw i)]
  rw [h1, ← h3, ← h4]
  exact h2

lemma score_as_density_ratio (M : StatisticalManifold n m) (θ : ParamSpace n)
    (i : Fin m) (j : Fin n) :
    score M θ i j =
      deriv (fun t : ℝ => M.density (Function.update θ j t) i) (θ j) /
        M.density θ i := by
  unfold score
  have hdiff := M.partialDifferentiable θ i j
  have hpos : M.density (Function.update θ j (θ j)) i ≠ 0 := by
    simpa only [Function.update_eq_self] using ne_of_gt (M.density_pos θ i)
  simpa only [Function.update_eq_self] using deriv.log hdiff hpos

theorem score_expectation_zero (M : StatisticalManifold n m) (θ : ParamSpace n)
    (j : Fin n)
    (hreg : ∑ i : Fin m,
      deriv (fun t : ℝ => M.density (Function.update θ j t) i) (θ j) = 0) :
    ∑ i : Fin m, M.density θ i * score M θ i j = 0 := by
  have h1 : ∀ i, M.density θ i * score M θ i j =
      deriv (fun t : ℝ => M.density (Function.update θ j t) i) (θ j) := by
    intro i
    rw [score_as_density_ratio]
    exact mul_div_cancel₀ _ (ne_of_gt (M.density_pos θ i))
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  exact hreg

theorem fisher_information_symmetric (M : StatisticalManifold n m) (θ : ParamSpace n) :
    (fisherInformation M θ)ᵀ = fisherInformation M θ := by
  ext j k
  simp only [fisherInformation, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fisher_information_psd (M : StatisticalManifold n m) (θ : ParamSpace n)
    (v : Fin n → ℝ) :
    dotProduct v (fisherInformation M θ *ᵥ v) ≥ 0 := by
  rw [fisher_quadratic_form]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (le_of_lt (M.density_pos θ i)) (pow_two_nonneg _)

/-- Fisher information is positive definite when the score vectors span every direction. -/
theorem fisher_information_metric_positive_definite (M : StatisticalManifold n m)
    (θ : ParamSpace n)
    (hreg : ∀ v : Fin n → ℝ, v ≠ 0 →
      ∃ i : Fin m, ∑ j : Fin n, v j * score M θ i j ≠ 0) :
    ∀ v : Fin n → ℝ, v ≠ 0 → dotProduct v (fisherInformation M θ *ᵥ v) > 0 := by
  intro v hv
  rw [fisher_quadratic_form]
  rcases hreg v hv with ⟨i0, hi0⟩
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (le_of_lt (M.density_pos θ i)) (pow_two_nonneg _)
  · exact ⟨i0, Finset.mem_univ i0,
      mul_pos (M.density_pos θ i0) (pow_two_pos_of_ne_zero hi0)⟩

structure UnbiasedEstimator (n m : ℕ) [NeZero n] (M : StatisticalManifold n m) where
  estimate : Fin m → ℝ
  unbiased : ∀ θ, ∑ i, M.density θ i * estimate i = θ (0 : Fin n)

/-- Scalar Rao–Cramér lower bound for the first coordinate of an unbiased estimator. -/
theorem rao_cramer_lower_bound (n m : ℕ) [NeZero n] (M : StatisticalManifold n m)
    (θ : ParamSpace n) (T : UnbiasedEstimator n m M)
    (hreg_score : ∑ i,
      deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i)
        (θ (0 : Fin n)) = 0)
    (hI : fisherInformation M θ (0 : Fin n) (0 : Fin n) > 0) :
    ∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) ^ 2 ≥
      1 / fisherInformation M θ (0 : Fin n) (0 : Fin n) := by
  have h_cov_one :
      ∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) *
        score M θ i (0 : Fin n) = 1 := by
    have h1 :
        ∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) *
            score M θ i (0 : Fin n) =
          (∑ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n)) -
            θ (0 : Fin n) * ∑ i, M.density θ i * score M θ i (0 : Fin n) := by
      calc
        _ = ∑ i, (M.density θ i * T.estimate i * score M θ i (0 : Fin n) -
            θ (0 : Fin n) * (M.density θ i * score M θ i (0 : Fin n))) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (∑ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n)) -
            ∑ i, θ (0 : Fin n) * (M.density θ i * score M θ i (0 : Fin n)) := by
          rw [Finset.sum_sub_distrib]
        _ = _ := by rw [Finset.mul_sum]
    have h2 : ∑ i, M.density θ i * score M θ i (0 : Fin n) = 0 :=
      score_expectation_zero M θ (0 : Fin n) hreg_score
    have h3 : ∑ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n) = 1 := by
      have h4 : ∀ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n) =
          T.estimate i *
            deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i)
              (θ (0 : Fin n)) := by
        intro i
        rw [score_as_density_ratio]
        calc
          _ = T.estimate i * (M.density θ i *
              (deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i)
                (θ (0 : Fin n)) / M.density θ i)) := by ring
          _ = _ := by rw [mul_div_cancel₀ _ (ne_of_gt (M.density_pos θ i))]
      rw [Finset.sum_congr rfl (fun i _ => h4 i)]
      have h5 : HasDerivAt
          (fun t => ∑ i, T.estimate i * M.density (Function.update θ (0 : Fin n) t) i)
          (∑ i, T.estimate i *
            deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i)
              (θ (0 : Fin n))) (θ (0 : Fin n)) := by
        apply HasDerivAt.fun_sum
        intro i _
        exact (M.partialDifferentiable θ i (0 : Fin n)).hasDerivAt.const_mul
          (T.estimate i)
      rw [← h5.deriv]
      have h6 : ∀ t,
          ∑ i, T.estimate i * M.density (Function.update θ (0 : Fin n) t) i = t := by
        intro t
        have h7 : ∑ i, M.density (Function.update θ (0 : Fin n) t) i *
            T.estimate i = t := by
          have h8 := T.unbiased (Function.update θ (0 : Fin n) t)
          simpa only [Function.update_self] using h8
        simpa only [mul_comm] using h7
      have h7 :
          (fun t => ∑ i, T.estimate i * M.density (Function.update θ (0 : Fin n) t) i) =
            (fun t : ℝ => t) := by
        funext t
        exact h6 t
      rw [h7]
      simp
    rw [h1, h2]
    simpa only [mul_zero, sub_zero] using h3
  have h_cs := cauchy_schwarz_weighted (M.density θ)
    (fun i => T.estimate i - θ (0 : Fin n)) (fun i => score M θ i (0 : Fin n))
    (fun i => le_of_lt (M.density_pos θ i))
  have h_lhs :
      (∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) *
        score M θ i (0 : Fin n)) ^ 2 = 1 := by
    rw [h_cov_one]
    norm_num
  have h_rhs2 : ∑ i, M.density θ i * (score M θ i (0 : Fin n)) ^ 2 =
      fisherInformation M θ (0 : Fin n) (0 : Fin n) := by
    simp only [pow_two, fisherInformation, mul_assoc]
  rw [h_lhs, h_rhs2] at h_cs
  have h_ineq : 1 ≤
      (∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) ^ 2) *
        fisherInformation M θ (0 : Fin n) (0 : Fin n) := by
    linarith
  exact (div_le_iff₀ hI).mpr h_ineq
