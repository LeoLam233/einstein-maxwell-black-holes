import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LINEAR_WINDOWS_FINITE_HEIGHT_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_PRINCIPAL_SMOOTH_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2

/-! The frozen same physical coefficients select positive
Schauder windows and actual smooth reference-density bounds
before any load is approximated or any graph is solved. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

def actualFillingNativeWrittenDrift
    (A H : ActualSpatialMetricAtlas B) (w : B→ℝ) (p : B) (j : Ix3) (y : SpaceModel) : ℝ :=
  ∑ i : Ix3,chartDirectional (endUnitAxis i) (fun z=>actualFillingNativeWrittenPrincipal A H w p z i j) y

set_option maxHeartbeats 1950000 in
theorem actualFilling_same_metric_supplies_fixed_buffer_windows_and_density
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sym : ∀ q y,y∈(A.chart q).target→∀ i j,((H.metric q y)⁻¹) i j=((H.metric q y)⁻¹) j i)
    (ell : ∀ q y,y∈(A.chart q).target→∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric q y)⁻¹) i j*v j*v i))
    (α : ℝ) (α₀ : 0<α) (α₁ : α<1) (p : B) :
    ∃ R>0,R≤1/2 ∧ closedBall (A.chart p p) (2*R)⊆(A.chart p).target ∧
      Nonempty (ActualFillingFixedLinearWindow (A.chart p p) R α
        (actualFillingNativeWrittenPrincipal A H w p) (actualFillingNativeWrittenDrift A H w p)) ∧
      ∃ C≥0,ActualGraphLocalScalarHolderBound (closedBall (A.chart p p) R) α C
        (actualHorizontalChartDensity (A.metric p)) := by
  let e := A.chart p
  let z := e p
  have zT : z∈e.target := e.map_source (A.memSource p)
  obtain ⟨r,r₀,rt⟩ := Metric.isOpen_iff.mp e.open_target z zT
  let R := min (r/4) (1/4)
  have R₀ : 0<R := lt_min (by positivity) (by norm_num)
  have R₁ : R≤1/2 := (min_le_right _ _).trans (by norm_num)
  have Rt : closedBall z (2*R)⊆e.target := by
    exact (closedBall_subset_ball (by have q : R≤r/4 := min_le_left _ _;linarith only [q,r₀])).trans rt
  let c := actualFillingNativeWrittenPrincipal A H w p
  let b := actualFillingNativeWrittenDrift A H w p
  let ρ := actualHorizontalChartDensity (A.metric p)
  have rj (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>c y i j) e.target :=
    actualFilling_native_written_principal_same_density_smooth A H HC w wS p (he p) i j
  have Cb (j : Ix3) : ContDiffOn ℝ ∞ (b j) e.target := by
    unfold b actualFillingNativeWrittenDrift
    exact ContDiffOn.sum (fun i _=>((rj i j).fderiv_of_isOpen e.open_target (m:=∞) (by simp)).clm_apply
      contDiffOn_const)
  have bt : ball z (2*R)⊆e.target := ball_subset_closedBall.trans Rt
  have small : closedBall z R⊆e.target :=
    (closedBall_subset_closedBall (by linarith only [R₀])).trans Rt
  have symC (y : SpaceModel) (Y : y∈ball z R) (i j : Ix3) : c y i j=c y j i := by
    change (ρ y*w (e.symm y))*((H.metric p y)⁻¹) i j=(ρ y*w (e.symm y))*((H.metric p y)⁻¹) j i
    rw [sym p y (small (ball_subset_closedBall Y)) i j]
  have cpos (y : SpaceModel) (Y : y∈closedBall z R) (v : SpaceModel) (V : v≠0) :
      0<(∑ i : Ix3,∑ j : Ix3,c y i j*v j*v i) := by
    have h : (∑ i : Ix3,∑ j : Ix3,c y i j*v j*v i)=
        (ρ y*w (e.symm y))*(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change ((ρ y*w (e.symm y))*((H.metric p y)⁻¹) i j)*v j*v i=_
      ring
    rw [h]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (A.metricPositive p y (small Y))) (w₀ _))
      (ell p y (small Y) v V)
  obtain ⟨κ,κ₀,_,_,_,we⟩ := actualFilling_same_compact_buffer_uniform_ellipticity
    (closedBall z R) (isCompact_closedBall _ _) c (fun i j=>((rj i j).mono small).continuousOn) cpos
  have ec (y : SpaceModel) (Y : y∈ball z R) (v : SpaceModel) :
      κ*‖v‖^2≤spinPhysicalQuadratic (c y) (fun i=>v i) := by
    refine (we y (ball_subset_closedBall Y) v).trans_eq ?_
    unfold spinPhysicalQuadratic
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
    ring
  have W := actualFilling_fixed_linear_windows_from_true_smooth_coefficients z R α κ R₀ R₁ α₀ α₁ κ₀ c b
    (fun i j=>((rj i j).of_le (by simp)).mono bt) (fun j=>((Cb j).of_le (by simp)).mono bt) symC ec
  refine ⟨R,R₀,R₁,Rt,W,?_⟩
  have ρC : ContDiffOn ℝ ∞ ρ e.target :=
    (actualMatrix_det_contDiffOn e.target (A.metric p) (A.metricSmooth p)).sqrt
      (fun y Y=>(A.metricPositive p y Y).ne')
  exact actualGraph_Holder_coefficient_from_smooth_actual_range (closedBall z R) (closedBall z R)
    (isCompact_closedBall _ _) (convex_closedBall _ _) id ρ
    (fun y Y=>(ρC.contDiffAt (e.open_target.mem_nhds (small Y))).of_le (by simp))
    α 1 α₀ α₁.le zero_le_one (fun _ Y=>Y)
    (actualGraph_compact_ball_diameter_at_most_one z R R₁) (fun _ _ _ _=>by simp)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_metric_supplies_fixed_buffer_windows_and_density
