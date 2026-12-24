import integration_tod3.SpinActualCubeUniformSobolev
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The three genuine coordinate derivative limits give the full
Fréchet derivative in the actual product chart. The product axes
supply an explicit operator-norm estimate, so this passage is not
merely componentwise at a point. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter MeasureTheory ContinuousLinearMap SpinCompactness
open scoped Topology ContDiff
noncomputable section

def cubeReadX : CubePoint→L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ×ℝ) ℝ)
def cubeReadY : CubePoint→L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ×ℝ) ℝ)
def cubeReadZ : CubePoint→L[ℝ] ℝ := snd ℝ (ℝ×ℝ) ℝ

def cubeCovector (a b c : ℝ) : CubePoint→L[ℝ] ℝ :=
  a • cubeReadX+b • cubeReadY+c • cubeReadZ

theorem cubeCovector_apply (a b c : ℝ) (p : CubePoint) :
    cubeCovector a b c p=a*p.1.1+b*p.1.2+c*p.2 := by
  simp [cubeCovector,cubeReadX,cubeReadY,cubeReadZ,smul_eq_mul]

theorem cubeCovector_axes (L : CubePoint→L[ℝ] ℝ) :
    cubeCovector (L cubeDirectionX) (L cubeDirectionY) (L cubeDirectionZ)=L := by
  apply ContinuousLinearMap.ext
  intro p
  have P : p.1.1 • cubeDirectionX+p.1.2 • cubeDirectionY+p.2 • cubeDirectionZ=p := by
    rcases p with ⟨⟨x,y⟩,z⟩
    simp [cubeDirectionX,cubeDirectionY,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  rw [cubeCovector_apply,←congrArg L P]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem cubeCovector_dist_le (a b c d e f : ℝ) :
    dist (cubeCovector a b c) (cubeCovector d e f)≤dist a d+dist b e+dist c f := by
  rw [dist_eq_norm,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  apply opNorm_le_bound _ (by positivity)
  intro p
  have X : |p.1.1|≤‖p‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have Y : |p.1.2|≤‖p‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have Z : |p.2|≤‖p‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact le_max_right _ _
  have P : (cubeCovector a b c-cubeCovector d e f) p =
      (a-d)*p.1.1+(b-e)*p.1.2+(c-f)*p.2 := by
    simp only [sub_apply,cubeCovector_apply]
    ring
  rw [P,Real.norm_eq_abs]
  calc
    _≤|(a-d)*p.1.1+(b-e)*p.1.2|+|(c-f)*p.2| := abs_add_le _ _
    _≤|(a-d)*p.1.1|+|(b-e)*p.1.2|+|(c-f)*p.2| := add_le_add (abs_add_le _ _) le_rfl
    _≤(|a-d|+|b-e|+|c-f|)*‖p‖ := by
      simp only [abs_mul,add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left X (abs_nonneg _))
        (mul_le_mul_of_nonneg_left Y (abs_nonneg _))) (mul_le_mul_of_nonneg_left Z (abs_nonneg _))

theorem cubeCovector_uniform
    {a b c : ℕ→CubePoint→ℝ} {A B C : CubePoint→ℝ}
    (A₁ : TendstoUniformly a A atTop) (B₁ : TendstoUniformly b B atTop) (C₁ : TendstoUniformly c C atTop) :
    TendstoUniformly (fun n x=>cubeCovector (a n x) (b n x) (c n x))
      (fun x=>cubeCovector (A x) (B x) (C x)) atTop := by
  rw [Metric.tendstoUniformly_iff] at A₁ B₁ C₁ ⊢
  intro ε hε
  have h : 0<ε/3 := by positivity
  filter_upwards [A₁ _ h,B₁ _ h,C₁ _ h] with n an bn cn x
  exact (cubeCovector_dist_le _ _ _ _ _ _).trans_lt (by linarith [an x,bn x,cn x])

theorem cubeCovector_smooth {k : WithTop ENat} {a b c : CubePoint→ℝ}
    (A : ContDiff ℝ k a) (B : ContDiff ℝ k b) (C : ContDiff ℝ k c) :
    ContDiff ℝ k (fun x=>cubeCovector (a x) (b x) (c x)) :=
  ((A.smul contDiff_const).add (B.smul contDiff_const)).add (C.smul contDiff_const)

theorem cube_uniform_value_and_derivatives
    {U a b c : ℕ→CubePoint→ℝ} {q A B C : CubePoint→ℝ}
    (hU : TendstoUniformly U q atTop)
    (A₁ : TendstoUniformly a A atTop) (B₁ : TendstoUniformly b B atTop) (C₁ : TendstoUniformly c C atTop)
    (ds : ∀ n,Differentiable ℝ (U n))
    (da : ∀ n,chartDirectional cubeDirectionX (U n)=a n)
    (db : ∀ n,chartDirectional cubeDirectionY (U n)=b n)
    (dc : ∀ n,chartDirectional cubeDirectionZ (U n)=c n) :
    ∀ x,HasFDerivAt q (cubeCovector (A x) (B x) (C x)) x := by
  refine hasFDerivAt_of_tendstoUniformly (cubeCovector_uniform A₁ B₁ C₁) ?_ (fun x=>hU.tendsto_at x)
  intro n x
  have Q := cubeCovector_axes (fderiv ℝ (U n) x)
  change cubeCovector (chartDirectional cubeDirectionX (U n) x)
    (chartDirectional cubeDirectionY (U n) x) (chartDirectional cubeDirectionZ (U n) x)
      =fderiv ℝ (U n) x at Q
  rw [da,db,dc] at Q
  rw [Q]
  exact (ds n x).hasFDerivAt

#print axioms cubeCovector_dist_le
#print axioms cube_uniform_value_and_derivatives
end
end EMClassification.Tod3.SpinWeak

