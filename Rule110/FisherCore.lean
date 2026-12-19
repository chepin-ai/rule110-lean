import Mathlib

namespace Proof_ModernInformationGeometry

open BigOperators Real Matrix

-- Helper lemmas
lemma deriv_finset_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    deriv (fun t => ∑ i : ι, f i t) x = ∑ i : ι, deriv (f i) x := by
  have h1 : ∀ i, HasDerivAt (f i) (deriv (f i) x) x := fun i => (h i).hasDerivAt
  have h2 : HasDerivAt (fun t => ∑ i, f i t) (∑ i, deriv (f i) x) x := by
    apply HasDerivAt.sum; intro i _; exact h1 i
  rw [h2.deriv]

lemma fisher_quadratic_form {n m : ℕ} (M : StatisticalManifold n m) (θ : ParamSpace n) (v : Fin n → ℝ) :
    Matrix.dotProduct v (fisherInformation M θ *ᵥ v) =
    ∑ i : Fin m, M.density θ i * (∑ j : Fin n, v j * score M θ i j) ^ 2 := by
  simp [fisherInformation, Matrix.mulVec, Matrix.dotProduct]
  calc
    ∑ k, v k * (∑ j, (∑ i, M.density θ i * score M θ i j * score M θ i k) * v j)
      = ∑ k, ∑ j, ∑ i, v k * M.density θ i * score M θ i j * score M θ i k * v j := by
        simp [Finset.mul_sum]; congr; funext k; congr; funext j; simp [Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, v k * M.density θ i * score M θ i j * score M θ i k * v j := by
        rw [Finset.sum_comm]; congr; funext i; rw [Finset.sum_comm]
    _ = ∑ i, M.density θ i * ∑ k, ∑ j, v k * score M θ i j * score M θ i k * v j := by
        congr; funext i; simp [Finset.mul_sum]; congr; funext k; simp [Finset.mul_sum]; congr; funext j; ring
    _ = ∑ i, M.density θ i * ∑ k, v k * score M θ i k * ∑ j, v j * score M θ i j := by
        congr; funext i; congr; funext k; rw [Finset.sum_mul]; congr; funext j; ring
    _ = ∑ i, M.density θ i * (∑ k, v k * score M θ i k) * (∑ j, v j * score M θ i j) := by
        congr; funext i; rw [Finset.sum_mul]
    _ = ∑ i, M.density θ i * (∑ j, v j * score M θ i j) ^ 2 := by congr; funext i; ring

lemma cauchy_schwarz_weighted {n : ℕ} (w a b : Fin n → ℝ) (hw : ∀ i, w i ≥ 0) :
    (∑ i, w i * a i * b i) ^ 2 ≤ (∑ i, w i * a i ^ 2) * (∑ i, w i * b i ^ 2) := by
  let a' := fun i => Real.sqrt (w i) * a i
  let b' := fun i => Real.sqrt (w i) * b i
  have h1 : ∑ i, w i * a i * b i = ∑ i, a' i * b' i := by
    congr; funext i; rw [show w i = (Real.sqrt (w i)) ^ 2 by exact Real.sq_sqrt (hw i)]; ring
  rw [h1]
  have h2 : (∑ i, a' i * b' i) ^ 2 ≤ (∑ i, a' i ^ 2) * (∑ i, b' i ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq
  have h3 : ∑ i, a' i ^ 2 = ∑ i, w i * a i ^ 2 := by congr; funext i; rw [show (Real.sqrt (w i)) ^ 2 = w i by exact Real.sq_sqrt (hw i)]; ring
  have h4 : ∑ i, b' i ^ 2 = ∑ i, w i * b i ^ 2 := by congr; funext i; rw [show (Real.sqrt (w i)) ^ 2 = w i by exact Real.sq_sqrt (hw i)]; ring
  rw [h3, h4] at h2; exact h2

def variance {m : ℕ} (p : Fin m → ℝ) (X : Fin m → ℝ) : ℝ :=
  ∑ i, p i * (X i - ∑ j, p j * X j) ^ 2

def covariance {m : ℕ} (p : Fin m → ℝ) (X Y : Fin m → ℝ) : ℝ :=
  ∑ i, p i * (X i - ∑ j, p j * X j) * (Y i - ∑ j, p j * Y j)

-- Section 1: Statistical Manifolds
def ParamSpace (n : ℕ) := Fin n → ℝ

structure StatisticalManifold (n m : ℕ) where
  density : ParamSpace n → Fin m → ℝ
  density_pos : ∀ θ i, density θ i > 0
  sums_to_one : ∀ θ, ∑ i : Fin m, density θ i = 1
  differentiable : ∀ i, Differentiable ℝ (fun θ => density θ i)
  partialDifferentiable : ∀ θ i j, DifferentiableAt ℝ (fun t : ℝ => density (Function.update θ j t) i) (θ j)

noncomputable def score (M : StatisticalManifold n m) (θ : ParamSpace n) (i : Fin m) (j : Fin n) : ℝ :=
  deriv (fun t : ℝ => Real.log (M.density (Function.update θ j t) i)) (θ j)

noncomputable def fisherInformation (M : StatisticalManifold n m) (θ : ParamSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k => ∑ i : Fin m, M.density θ i * score M θ i j * score M θ i k

lemma score_as_density_ratio (M : StatisticalManifold n m) (θ : ParamSpace n) (i : Fin m) (j : Fin n) :
    score M θ i j = deriv (fun t : ℝ => M.density (Function.update θ j t) i) (θ j) / M.density θ i := by
  rw [score]
  have h_pos : M.density θ i > 0 := M.density_pos θ i
  have h_diff := M.partialDifferentiable θ i j
  have h_log_diff : DifferentiableAt ℝ Real.log (M.density (Function.update θ j (θ j)) i) := by
    apply Real.differentiableAt_log; rw [Function.update_self]; exact ne_of_gt h_pos
  rw [show deriv (fun t => Real.log (M.density (Function.update θ j t) i)) (θ j) =
      deriv Real.log (M.density (Function.update θ j (θ j)) i) * deriv (fun t => M.density (Function.update θ j t) i) (θ j)
      by apply deriv.comp (θ j) <;> assumption]
  rw [Real.deriv_log (ne_of_gt h_pos)]
  all_goals field_simp [h_pos]

theorem score_expectation_zero (M : StatisticalManifold n m) (θ : ParamSpace n) (j : Fin n)
    (hreg : ∑ i : Fin m, deriv (fun t : ℝ => M.density (Function.update θ j t) i) (θ j) = 0) :
    ∑ i : Fin m, M.density θ i * score M θ i j = 0 := by
  have h1 : ∀ i, M.density θ i * score M θ i j = deriv (fun t : ℝ => M.density (Function.update θ j t) i) (θ j) := by
    intro i; rw [score_as_density_ratio]; field_simp [M.density_pos θ i]
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]; exact hreg

theorem fisher_information_symmetric (M : StatisticalManifold n m) (θ : ParamSpace n) :
    (fisherInformation M θ)ᵀ = fisherInformation M θ := by
  ext j k; simp [fisherInformation, pow_two]; rw [Finset.sum_congr rfl (fun i _ => by ring)]

theorem fisher_information_psd (M : StatisticalManifold n m) (θ : ParamSpace n) (v : Fin n → ℝ) :
    Matrix.dotProduct v (fisherInformation M θ *ᵥ v) ≥ 0 := by
  rw [fisher_quadratic_form]; apply Finset.sum_nonneg; intro i _
  apply mul_nonneg; exact le_of_lt (M.density_pos θ i); apply pow_two_nonneg

/-- Fisher information metric is positive definite under regularity conditions. -/
theorem fisher_information_metric_positive_definite (M : StatisticalManifold n m) (θ : ParamSpace n)
    (hreg : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, ∑ j : Fin n, v j * score M θ i j ≠ 0) :
    ∀ v : Fin n → ℝ, v ≠ 0 → Matrix.dotProduct v (fisherInformation M θ *ᵥ v) > 0 := by
  intro v hv
  rw [fisher_quadratic_form]
  rcases hreg v hv with ⟨i0, hi0⟩
  apply Finset.sum_pos
  · intro i _; apply mul_nonneg; exact le_of_lt (M.density_pos θ i); apply pow_two_nonneg
  · use i0; constructor; exact Finset.mem_univ i0
    apply mul_pos; exact M.density_pos θ i0; exact pow_two_pos_of_ne_zero hi0

structure UnbiasedEstimator (n m : ℕ) (M : StatisticalManifold n m) where
  estimate : Fin m → ℝ
  unbiased : ∀ θ, ∑ i, M.density θ i * estimate i = θ (0 : Fin n)

/-- Rao-Cramér lower bound: Var(T) ≥ 1 / I(θ) for unbiased estimators. -/
theorem rao_cramer_lower_bound (n m : ℕ) [NeZero n] (M : StatisticalManifold n m) (θ : ParamSpace n)
    (T : UnbiasedEstimator n m M)
    (hreg_score : ∑ i, deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i) (θ (0 : Fin n)) = 0)
    (hI : fisherInformation M θ (0 : Fin n) (0 : Fin n) > 0) :
    ∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) ^ 2 ≥ 1 / fisherInformation M θ (0 : Fin n) (0 : Fin n) := by
  have h_cov_one : ∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) * score M θ i (0 : Fin n) = 1 := by
    have h1 : ∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) * score M θ i (0 : Fin n) =
        ∑ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n) - θ (0 : Fin n) * ∑ i, M.density θ i * score M θ i (0 : Fin n) := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; funext i; ring
    rw [h1]
    have h2 : ∑ i, M.density θ i * score M θ i (0 : Fin n) = 0 := score_expectation_zero M θ (0 : Fin n) hreg_score
    rw [h2]; simp
    have h3 : ∑ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n) = 1 := by
      have h4 : ∀ i, M.density θ i * T.estimate i * score M θ i (0 : Fin n) =
          T.estimate i * deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i) (θ (0 : Fin n)) := by
        intro i; rw [score_as_density_ratio, mul_div_assoc]; field_simp [M.density_pos θ i]
      rw [Finset.sum_congr rfl (fun i _ => h4 i)]
      have h5 : HasDerivAt (fun t => ∑ i, T.estimate i * M.density (Function.update θ (0 : Fin n) t) i)
          (∑ i, T.estimate i * deriv (fun t => M.density (Function.update θ (0 : Fin n) t) i) (θ (0 : Fin n))) (θ (0 : Fin n)) := by
        apply HasDerivAt.sum; intro i _
        exact (M.partialDifferentiable θ i 0).mul (differentiableAt_const (T.estimate i))
      rw [h5.deriv]
      have h6 : ∀ t, ∑ i, T.estimate i * M.density (Function.update θ (0 : Fin n) t) i = t := by
        intro t; have h7 : ∑ i, M.density (Function.update θ (0 : Fin n) t) i * T.estimate i = t := by
          have h8 := T.unbiased (Function.update θ (0 : Fin n) t); simpa [Function.update_self] using h8
        simpa [mul_comm] using h7
      have h7 : (fun t => ∑ i, T.estimate i * M.density (Function.update θ (0 : Fin n) t) i) = (fun t : ℝ => t) := by
        funext t; exact h6 t
      rw [h7]; simp
    linarith
  have h_cs := cauchy_schwarz_weighted (M.density θ) (fun i => T.estimate i - θ (0 : Fin n)) (fun i => score M θ i (0 : Fin n))
    (fun i => le_of_lt (M.density_pos θ i))
  have h_lhs : (∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) * score M θ i (0 : Fin n)) ^ 2 = 1 := by rw [h_cov_one]; norm_num
  have h_rhs2 : ∑ i, M.density θ i * (score M θ i (0 : Fin n)) ^ 2 = fisherInformation M θ (0 : Fin n) (0 : Fin n) := by simp only [pow_two, fisherInformation]
  rw [h_lhs] at h_cs; rw [h_rhs2] at h_cs
  have h_ineq : 1 ≤ (∑ i, M.density θ i * (T.estimate i - θ (0 : Fin n)) ^ 2) * fisherInformation M θ (0 : Fin n) (0 : Fin n) := by linarith
  have h_pos : fisherInformation M θ (0 : Fin n) (0 : Fin n) > 0 := hI
  exact (le_div_iff₀ h_pos).mpr h_ineq
