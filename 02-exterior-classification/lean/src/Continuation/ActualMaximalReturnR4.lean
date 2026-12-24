import C30RLead14OriginalReturn
import TOD6_HORIZON_PHYSICAL_AFFINE_CONNECTION_COVARIANT_R5
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- In the same physical affine tilt, the first and second fundamental
forms, and hence the true maximal equation, are exactly the ones of
the original immersed section. In particular, converting the limit
back does not require another variational or curvature hypothesis. -/
theorem c30rLead14_true_affine_ambient_return_preserves_the_actual_graph_equation
    (G : Cov2) (b : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (C : ContDiffAt ℝ 2 j x)
    (sym : ∀ z i k,G z i k=G z k i)
    (bsym : ∀ a c,chartB G (b+L (j x)) a c=chartB G (b+L (j x)) c a)
    (g : MetricJetAt G (b+L (j x))) (d : (G (b+L (j x))).det<0)
    (g' : MetricJetAt (nullFluxBoxMetric G b L) (j x)) :
    let j' := fun y=>b+L (j y)
    let n' := L ∘ n
    let G' := nullFluxBoxMetric G b L
    actualGraphImmersionNativeH G j' x=actualGraphImmersionNativeH G' j x ∧
      actualGraphImmersionNativeK G j' n' x=actualGraphImmersionNativeK G' j n x ∧
      actualGraphImmersionMaximalGauge G j' n' x=actualGraphImmersionMaximalGauge G' j n x := by
  intro j' n' G'
  have jD : DifferentiableAt ℝ j x := C.differentiableAt (by norm_num)
  have jC' : ContDiffAt ℝ 2 j' x := contDiffAt_const.add (L.contDiff.contDiffAt.comp x C)
  have j'D : DifferentiableAt ℝ j' x := jC'.differentiableAt (by norm_num)
  have dh : fderiv ℝ j' x=L.toContinuousLinearMap.comp (fderiv ℝ j x) :=
    ((L.toContinuousLinearMap.hasFDerivAt.comp x jD.hasFDerivAt).const_add b).fderiv
  have dhNear : fderiv ℝ j'=ᶠ[𝓝 x] fun y=>L.toContinuousLinearMap.comp (fderiv ℝ j y) := by
    filter_upwards [C.eventually (by decide)] with y H
    have Y := H.differentiableAt (by norm_num)
    exact ((L.toContinuousLinearMap.hasFDerivAt.comp y Y.hasFDerivAt).const_add b).fderiv
  have C2 : ContDiffAt ℝ ((1:WithTop ENat)+1) j x := by simpa only [one_add_one_eq_two] using C
  have C2' : ContDiffAt ℝ ((1:WithTop ENat)+1) j' x := by simpa only [one_add_one_eq_two] using jC'
  have hdd : DifferentiableAt ℝ (fderiv ℝ j) x :=
    C2.fderiv_right_succ.differentiableAt (by norm_num : (1:WithTop ENat)≠0)
  have hd'd : DifferentiableAt ℝ (fderiv ℝ j') x :=
    C2'.fderiv_right_succ.differentiableAt (by norm_num : (1:WithTop ENat)≠0)
  have d2 (v w : SpaceModel) :
      fderiv ℝ (fderiv ℝ j') x v w=L (fderiv ℝ (fderiv ℝ j) x v w) := by
    let A : (SpaceModel→L[ℝ]SpaceTimeModel)→L[ℝ]SpaceTimeModel :=
      ContinuousLinearMap.apply ℝ SpaceTimeModel w
    have W : (A ∘ fderiv ℝ j') =ᶠ[𝓝 x] L ∘ A ∘ fderiv ℝ j :=
      dhNear.mono (fun y H=>congrArg (fun T : SpaceModel→L[ℝ]SpaceTimeModel => T w) H)
    have dd1 := (A.hasFDerivAt.comp x hd'd.hasFDerivAt).fderiv
    have dd2 := (L.toContinuousLinearMap.hasFDerivAt.comp x
      (A.hasFDerivAt.comp x hdd.hasFDerivAt)).fderiv
    have eq : fderiv ℝ (A ∘ fderiv ℝ j') x =
        fderiv ℝ (L.toContinuousLinearMap ∘ (A ∘ fderiv ℝ j)) x := W.fderiv_eq
    rw [dd1,dd2] at eq
    exact congrArg (fun T : SpaceModel→L[ℝ]SpaceTimeModel => T v) eq
  have prs (v w : SpaceModel) :
      immersionSecond G j' x v w=L (immersionSecond G' j x v w) := by
    rw [immersionSecond_apply,immersionSecond_apply,dh,d2,map_add]
    exact congrArg (fun z=>L (fderiv ℝ (fderiv ℝ j) x v w)+z)
      (horizon_affine_metric_connection_slots G b (j x) L sym bsym g d g'
        (fderiv ℝ j x v) (fderiv ℝ j x w)).symm
  have H : actualGraphImmersionNativeH G j' x=actualGraphImmersionNativeH G' j x := by
    ext i k
    change immersionMetric G j' x (endUnitAxis i) (endUnitAxis k)=
      immersionMetric G' j x (endUnitAxis i) (endUnitAxis k)
    simp only [immersionMetric,dh,ContinuousLinearMap.comp_apply]
    exact (nullFluxBoxMetric_bilinear G b L (j x) (fderiv ℝ j x (endUnitAxis i))
      (fderiv ℝ j x (endUnitAxis k))).symm
  have K : actualGraphImmersionNativeK G j' n' x=actualGraphImmersionNativeK G' j n x := by
    ext i k
    change -chartB G (j' x) (n' x) (immersionSecond G j' x (endUnitAxis i) (endUnitAxis k)) =
      -chartB G' (j x) (n x) (immersionSecond G' j x (endUnitAxis i) (endUnitAxis k))
    rw [prs]
    exact congrArg Neg.neg (nullFluxBoxMetric_bilinear G b L (j x) (n x)
      (immersionSecond G' j x (endUnitAxis i) (endUnitAxis k))).symm
  refine ⟨H,K,?_⟩
  simp only [actualGraphImmersionMaximalGauge,H,K]

set_option maxHeartbeats 0 in
/-- Use the very same actual inverse of the stationary projection.
The tilted maximal equation implies the original geometric maximal
equation of the recovered local stationary immersion, with the same
physical future normal. -/
theorem c30rLead14_original_stationary_inverse_of_true_tilted_maximal_patch_preserves_maximality
    (G : Cov2) (b : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (j n : SpaceModel→SpaceTimeModel) (P : SpaceModel→SpaceModel) (x : SpaceModel)
    (C : ContDiffAt ℝ 2 j (P x)) (PC : ContDiffAt ℝ 2 P x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ P y ∧ DifferentiableAt ℝ j (P y))
    (sym : ∀ z i k,G z i k=G z k i)
    (bsym : ∀ a c,chartB G (b+L (j (P x))) a c = chartB G (b+L (j (P x))) c a)
    (g : MetricJetAt G (b+L (j (P x)))) (d : (G (b+L (j (P x)))).det<0)
    (g' : MetricJetAt (nullFluxBoxMetric G b L) (j (P x)))
    (conn : MetricConnectionAt (nullFluxBoxMetric G b L) (j (P x)))
    (orth : ∀ a,chartB (nullFluxBoxMetric G b L) (j (P x)) (n (P x)) (fderiv ℝ j (P x) a)=0)
    (h : (actualGraphImmersionNativeH (nullFluxBoxMetric G b L) j (P x)).det≠0)
    (inv : (actualSpatialJacobian P x).det≠0) :
    actualGraphImmersionMaximalGauge G (fun y=>b+L (j (P y))) (L ∘ n ∘ P) x =
      actualGraphImmersionMaximalGauge (nullFluxBoxMetric G b L) j n (P x) := by
  have E := c30rLead14_true_affine_ambient_return_preserves_the_actual_graph_equation G b L
    (j∘P) (n∘P) x (C.comp x PC) sym bsym g d g'
  exact E.2.2.trans (actualGraph_same_true_maximal_condition_under_spatial_rechart
    (nullFluxBoxMetric G b L) j n P x conn C PC near orth h inv)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_affine_ambient_return_preserves_the_actual_graph_equation
#print axioms EMClassification.Tod4.c30rLead14_original_stationary_inverse_of_true_tilted_maximal_patch_preserves_maximality
