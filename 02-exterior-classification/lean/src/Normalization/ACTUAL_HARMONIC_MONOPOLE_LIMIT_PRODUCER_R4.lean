import TOD2_NORM_ACTUAL_HARMONIC_REST_MATRIX_LIMITS_R4

/-! Actual C30R harmonic rest-frame mass producer from the
genuine metric and first-jet far-ray asymptotics. The only
analytic input is the true original Newton/Schauder far-ray
limit; the inverse, volume, divergence, and monopole row
identification are supplied here. -/
namespace EMClassification
open Filter Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem original_actual_weighted_density_inverse_derivative_tendsto
    (g:Cov2) (x:ℕ→SpaceTimeModel) (R:ℕ→ℝ) (k i j:Ix4)
    (G:∀ a b:Ix4,Tendsto (fun z=>g (x z) a b) atTop (𝓝 (originalRestFlatMetric a b)))
    (S:∀ n,∀ a b:Ix4,ContDiffAt ℝ ∞ (fun y=>g y a b) (x n))
    (N:∀ n,(g (x n)).det<0)
    (P:Matrix Ix4 Ix4 ℝ)
    (J:∀ a b:Ix4,Tendsto (fun n=>R n*chartPartial (fun y=>g y a b) (x n) k)
      atTop (𝓝 (P a b))) :
    let η:=originalRestFlatMetric
    Tendsto (fun n=>R n*chartPartial (fun z=>originalHarmonicDensityInverse g z i j) (x n) k)
      atTop (𝓝 ((∑ a:Ix4,(η*P) a a)/2*η i j-(η*P*η) i j)) := by
  let η := originalRestFlatMetric
  let Q := fun n=>(g (x n))⁻¹
  let A := fun n=>R n • matrixChartPartial g (x n) k
  let D := fun n=>chartVolumeDensity g (x n)
  obtain ⟨I,V⟩ := original_actual_Lorentz_ray_inverse_volume_limits atTop g x G
  have J' (a b:Ix4) : Tendsto (fun n=>A n a b) atTop (𝓝 (P a b)) := J a b
  have QA := original_actual_matrix_ray_tendsto_mul atTop Q A η P I J'
  have QQ := original_actual_matrix_ray_tendsto_mul atTop (fun n=>Q n*A n) Q (η*P) η QA I
  have tr : Tendsto (fun n=>∑ a:Ix4,(Q n*A n) a a) atTop (𝓝 (∑ a:Ix4,(η*P) a a)) :=
    tendsto_finsetSum Finset.univ fun a _=>QA a a
  have C := ((((V.mul tr).div_const (2:ℝ)).mul (I i j)).sub (V.mul (QQ i j)))
  have E (n:ℕ) :
      R n*chartPartial (fun z=>originalHarmonicDensityInverse g z i j) (x n) k =
      ((D n*(∑ a:Ix4,(Q n*A n) a a))/2)*Q n i j-D n*(Q n*A n*Q n) i j := by
    rw [original_harmonic_density_inverse_actual_derivative g (x n) k i j (S n) (N n)]
    simp only [A,Q,D,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  exact (by simpa only [one_mul] using C.congr (fun n=>(E n).symm))

theorem original_actual_harmonic_monopole_from_true_metric_derivative_rays
    (g:Cov2) (B:Matrix Ix4 Ix4 ℝ) (symm:∀ i j,B i j=B j i)
    (x:Fin 3→ℕ→SpaceTimeModel) (R:ℕ→ℝ)
    (G:∀ a:Fin 3,∀ i j:Ix4,Tendsto (fun z=>g (x a z) i j) atTop (𝓝 (originalRestFlatMetric i j)))
    (S:∀ a:Fin 3,∀ n:ℕ,∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) (x a n))
    (N:∀ a n,(g (x a n)).det<0)
    (J:∀ (a k:Fin 3) (i j:Ix4),
      Tendsto (fun n=>R n*chartPartial (fun y=>g y i j) (x a n) k.succ)
        atTop (𝓝 ((if k=a then -B else 0) i j)))
    (harm:∀ (a:Fin 3) (j:Ix4) (n:ℕ),
      (∑ i:Fin 3,chartPartial (fun y=>originalHarmonicDensityInverse g y i.succ j)
        (x a n) i.succ)=0) :
    (∀ i:Fin 3,B 0 i.succ=0 ∧ B i.succ 0=0) ∧
    (∀ i j:Fin 3,B i.succ j.succ=if i=j then B 0 0 else 0) := by
  apply original_harmonic_spatial_rows_force_single_mass_monopole B symm
  apply original_harmonic_far_ray_divergence_removes_monopole_rows g B x R harm
  intro a j
  have W (k:Fin 3) :
      Tendsto (fun n=>R n*chartPartial (fun z=>originalHarmonicDensityInverse g z k.succ j)
        (x a n) k.succ) atTop
        (𝓝 (if k=a then originalRestHarmonicMonopoleRow B a.succ j else 0)) := by
    have E := original_actual_weighted_density_inverse_derivative_tendsto
      g (x a) R k.succ k.succ j (G a) (S a) (N a) (if k=a then -B else 0) (J a k)
    dsimp only at E
    by_cases h:k=a
    · subst k
      simp only [ite_true,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,Finset.sum_neg_distrib] at E ⊢
      convert E using 2
      unfold originalRestHarmonicMonopoleRow originalRestMonopoleTrace
      ring
    · simpa only [ite_eq_right h,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,Finset.sum_const_zero,
        zero_div,zero_mul,sub_zero] using E
  have Y := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun k _=>W k)
  simpa only [← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using Y

end
end EMClassification
#print axioms EMClassification.original_actual_weighted_density_inverse_derivative_tendsto
#print axioms EMClassification.original_actual_harmonic_monopole_from_true_metric_derivative_rays
