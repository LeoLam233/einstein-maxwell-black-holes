import TOD2_NORM_ACTUAL_WEINGARTEN
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NORMAL_JACOBI_ASSEMBLY_R2

/-! For the fixed tilted or normal subchart use the first and
second fundamental forms of the identical physical immersion.
No separate shape or tangential-connection functions are given. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphImmersionNativeH (G : Cov2) (j : SpaceModel→SpaceTimeModel) : SpatialCov2 :=
  fun x i k=>immersionMetric G j x (endUnitAxis i) (endUnitAxis k)

def actualGraphImmersionNativeKField
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel) :
    SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ :=
  (ContinuousLinearMap.compL ℝ SpaceModel SpaceTimeModel ℝ (-(chartB G (j x) (n x)))).comp
    (immersionSecond G j x)

def actualGraphImmersionNativeK
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) : SpatialCov2 :=
  fun x i k=>actualGraphImmersionNativeKField G j n x (endUnitAxis i) (endUnitAxis k)

theorem actualGraph_immersion_same_metric_differential
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x d u v : SpaceModel)
    (Q : MetricJetAt G (j x)) (J : ContDiffAt ℝ (1+1) j x) :
    immersionDM G j x d u v=endMatrixPair (endMatrixDiff (actualGraphImmersionNativeH G j) x d) u v := by
  let h := actualGraphImmersionNativeH G j
  have R (y : SpaceModel) : immersionMetric G j y u v=endMatrixPair (h y) u v :=
    (endMatrixPair_pullback (chartB G (j y)) (fderiv ℝ j y) u v).symm
  have D (i k : Ix3) : DifferentiableAt ℝ (fun y=>h y i k) x :=
    immersionMetric_diff Q J (endUnitAxis i) (endUnitAxis k)
  rw [immersionDM,show (fun y=>immersionMetric G j y u v)=
    (fun y=>endMatrixPair (h y) u v) from funext R]
  exact endMatrixPair_deriv D d u v

theorem actualGraph_immersion_same_shape_components
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x a b : SpaceModel) :
    endMatrixPair (actualGraphImmersionNativeK G j n x) a b=
      -chartB G (j x) (n x) (immersionSecond G j x a b) := by
  rw [show endMatrixPair (actualGraphImmersionNativeK G j n x) a b=
    actualGraphImmersionNativeKField G j n x a b from endMatrixPair_read _ _ _]
  rfl

theorem actualGraph_immersion_same_shape_symmetry
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x a b : SpaceModel)
    (Q : MetricConnectionAt G (j x)) (J : ContDiffAt ℝ (1+1) j x) :
    actualGraphImmersionNativeKField G j n x a b=actualGraphImmersionNativeKField G j n x b a := by
  change -chartB G (j x) (n x) (immersionSecond G j x a b)=
    -chartB G (j x) (n x) (immersionSecond G j x b a)
  rw [norm_cut_real_ambient_second_symm G j x a b Q J]

theorem actualGraph_immersion_actual_split_and_Weingarten
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x a b : SpaceModel)
    (Q : MetricJetAt G (j x)) (M : MetricConnectionAt G (j x))
    (J : ContDiffAt ℝ (1+1) j x) (N : DifferentiableAt ℝ n x)
    (U : ∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1)
    (Ortho : ∀ᶠ y in 𝓝 x,∀ v,chartB G (j y) (n y) (fderiv ℝ j y v)=0)
    (ng : ∀ v,(∀ w,chartB G (j x) w v=0)→v=0)
    (hd : IsUnit (actualGraphImmersionNativeH G j x).det) :
    let h := actualGraphImmersionNativeH G j
    let K := actualGraphImmersionNativeK G j n
    immersionSecond G j x a b=fderiv ℝ j x (normCutIntrinsicGamma h x a b)+
      actualGraphImmersionNativeKField G j n x a b • n x ∧
    normCutPullNabla G j n x a=fderiv ℝ j x (normCutShapeOperator h K x a) := by
  intro h K
  have eh : ∀ i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k) := fun _ _=>rfl
  have eK : ∀ i k,K x i k=
    -chartB G (j x) (n x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis k)) := fun _ _=>rfl
  refine ⟨?_,norm_cut_actual_Weingarten_in_original_frame G j n h K x a M J N eh hd
    (actualGraph_immersion_same_shape_components G j n x) Ortho U⟩
  have R := norm_cut_same_h_K_shape_split G j n h K x a b M Q J eh eK
    (fun d u v=>actualGraph_immersion_same_metric_differential G j x d u v Q J)
    U.self_of_nhds Ortho.self_of_nhds ng hd
  change immersionSecond G j x a b=fderiv ℝ j x (normCutIntrinsicGamma h x a b)+
    endMatrixPair (actualGraphImmersionNativeK G j n x) a b • n x at R
  rw [actualGraph_immersion_same_shape_components] at R
  exact R
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_immersion_same_metric_differential
#print axioms EMClassification.Tod4.actualGraph_immersion_same_shape_components
#print axioms EMClassification.Tod4.actualGraph_immersion_same_shape_symmetry
#print axioms EMClassification.Tod4.actualGraph_immersion_actual_split_and_Weingarten