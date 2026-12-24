import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_UNIFORM_FROM_SAME_MODULUS_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_SOLVE_R3
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The true three coordinate directions reconstruct the derivative
as a continuous linear map, with a fixed finite estimate in op norm. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped ContDiff BigOperators Topology
noncomputable section
set_option autoImplicit false

def normActualEuclideanAxisProjection (i:Ix3) : SpaceModel→L[ℝ]ℝ :=
  PiLp.proj 2 (fun _ : Ix3=>ℝ) i

def normActualAxisCovector (a:Ix3→ℝ) : SpaceModel→L[ℝ]ℝ :=
  ∑ i:Ix3,a i • normActualEuclideanAxisProjection i

theorem norm_actual_axis_covector_evaluation (a:Ix3→ℝ) (v:SpaceModel) :
    normActualAxisCovector a v=∑ i:Ix3,a i*v i := by
  unfold normActualAxisCovector
  rw [_root_.sum_apply]
  rfl

theorem norm_actual_axis_covector_reads_same_CLM (L:SpaceModel→L[ℝ]ℝ) :
    normActualAxisCovector (fun i=>L (endUnitAxis i))=L := by
  ext v
  rw [norm_actual_axis_covector_evaluation]
  have E : (∑i:Ix3,v i • endUnitAxis i)=v := by
    apply PiLp.ext
    intro j
    have A (i:Ix3) : endUnitAxis i j=(if i=j then 1 else 0) := rfl
    simp [A,mul_ite]
  conv_rhs => rw [←E,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem norm_actual_axis_covector_contDiff
    (n:WithTop ENat) (a:Ix3→SpaceModel→ℝ) (A:∀i,ContDiff ℝ n (a i)) :
    ContDiff ℝ n (fun x=>normActualAxisCovector (fun i=>a i x)) := by
  unfold normActualAxisCovector
  exact ContDiff.sum (fun i _=>(A i).smul contDiff_const)

theorem norm_actual_axis_covector_difference_bound (a b:Ix3→ℝ) :
    dist (normActualAxisCovector a) (normActualAxisCovector b)≤
      ∑i:Ix3,dist (a i) (b i)*‖normActualEuclideanAxisProjection i‖ := by
  rw [dist_eq_norm]
  unfold normActualAxisCovector
  rw [←Finset.sum_sub_distrib]
  change ‖∑ i:Ix3,(a i • normActualEuclideanAxisProjection i-b i • normActualEuclideanAxisProjection i)‖≤_
  have E : (∑i:Ix3,(a i • normActualEuclideanAxisProjection i-b i • normActualEuclideanAxisProjection i))=
      ∑i:Ix3,(a i-b i) • normActualEuclideanAxisProjection i :=
    Finset.sum_congr rfl (fun i _=>(sub_smul (a i) (b i) (normActualEuclideanAxisProjection i)).symm)
  rw [E]
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul,Real.dist_eq,Real.norm_eq_abs]

theorem norm_actual_axis_covector_compact_uniform
    (a:ℕ→Ix3→SpaceModel→ℝ) (b:Ix3→SpaceModel→ℝ) (S:Set SpaceModel)
    (H:∀ i,TendstoUniformlyOn (fun n=>a n i) (b i) atTop S) :
    TendstoUniformlyOn (fun n x=>normActualAxisCovector (fun i=>a n i x))
      (fun x=>normActualAxisCovector (fun i=>b i x)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε E
  let C := ∑i:Ix3,‖normActualEuclideanAxisProjection i‖
  have C0 : 0≤C := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let r := ε/(1+C)
  have r0 : 0<r := by unfold r;positivity
  have V (i:Ix3) : ∀ᶠ n in atTop,∀ x∈S,dist (b i x) (a n i x)<r :=
    Metric.tendstoUniformlyOn_iff.mp (H i) r r0
  have all : ∀ᶠ n in atTop,∀ i:Ix3,∀ x∈S,dist (b i x) (a n i x)<r := by
    simpa only [Finset.mem_univ,true_implies] using
      ((Filter.eventually_all_finset (Finset.univ:Finset Ix3)).2 (fun i (_:i∈(Finset.univ:Finset Ix3))=>V i))
  filter_upwards [all] with n en x hx
  refine (norm_actual_axis_covector_difference_bound _ _).trans_lt ?_
  have Z : (∑i:Ix3,dist (b i x) (a n i x)*‖normActualEuclideanAxisProjection i‖)≤r*C := by
    unfold C
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (en i x hx).le (norm_nonneg _))
  exact Z.trans_lt (by
    unfold r
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0<1+C)).2 (by nlinarith only [E]))

end
end EMClassification
#print axioms EMClassification.norm_actual_axis_covector_reads_same_CLM
#print axioms EMClassification.norm_actual_axis_covector_compact_uniform
