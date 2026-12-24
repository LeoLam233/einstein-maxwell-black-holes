import TOD2_REALIZATION_KN_ACTUAL_NATIVE_ALL_OBSERVATIONS_TEST_R2
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7

/-! Differentiability of an actual original BL curve follows
from the five actual scalar observations. The preferred
hemisphere chart chooses four of them even at a pole. -/
namespace EMClassification.KNConverse
open Set Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
local notation "E" => SpaceTimeModel

theorem kn_actual_real_curve_differentiable_from_same_native_observations
    (P:Parameters) (f:ℝ→KNExteriorCarrier P) (s:ℝ) (F:ContinuousAt f s) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    (∀i:Fin 5,DifferentiableAt ℝ (knExteriorGenuineObservations P i∘f) s) →
      MDifferentiableAt RModel STModel f s := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  change (∀i:Fin 5,DifferentiableAt ℝ (knExteriorGenuineObservations P i∘f) s) → _
  intro D
  apply mdifferentiableAt_iff_target.mpr
  refine ⟨F,?_⟩
  obtain ⟨j,b,_H,J⟩:=knActualProduct_chart_reads_original_tuple (knExteriorOpenRadial P) (f s)
  let σ:ℝ:=if b then 1 else -1
  let k:=knActualCyclicPoleMove j
  let a:=knExteriorGenuineObservations P
  let r:ℝ→KNFourProductModel:=fun z=>(a 0 (f z),a 1 (f z),
    a (k 0).succ.succ (f z),σ*a (k 1).succ.succ (f z))
  have H : DifferentiableAt ℝ (fun z:ℝ=>σ*a (k 1).succ.succ (f z)) s :=
    (differentiableAt_const σ).mul (D (k 1).succ.succ)
  have R : DifferentiableAt ℝ r s := (D 0).prodMk ((D 1).prodMk ((D (k 0).succ.succ).prodMk H))
  have read : ((extChartAt STModel (f s))∘f)=knProductToPublishedModel∘r := by
    funext z
    change knProductToPublishedModel (chartAt KNFourProductModel (f s) (f z))=knProductToPublishedModel (r z)
    exact congrArg (fun x:KNFourProductModel=>knProductToPublishedModel x) (J (f z))
  rw [read]
  exact mdifferentiableAt_iff_differentiableAt.mpr
    (knProductToPublishedModel.differentiableAt.comp s R)

theorem kn_actual_native_curve_velocity_is_given_by_exact_five_observed_derivatives
    (P:Parameters) (f:ℝ→KNExteriorCarrier P) (s:ℝ) (F:ContinuousAt f s) (v:KNModelVelocity) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    (∀i:Fin 5,HasDerivAt (knExteriorGenuineObservations P i∘f)
        (knActualNativeObservable v.1.1 v.1.2 v.2 i) s) →
      MDifferentiableAt RModel STModel f s∧knActualNativeBLVelocity P (f s) (velocity f s)=v := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  change (∀i:Fin 5,_)→_
  intro D
  have d := kn_actual_real_curve_differentiable_from_same_native_observations P f s F
    (fun i=>(D i).differentiableAt)
  refine ⟨d,?_⟩
  let v₀:=knActualNativeBLVelocity P (f s) (velocity f s)
  have R (i:Fin 5) : knActualNativeObservable v₀.1.1 v₀.1.2 v₀.2 i=
      knActualNativeObservable v.1.1 v.1.2 v.2 i := by
    have P₀ := kn_actual_native_observations_smooth_in_published_atlas P i
    have Pd : MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) (f s) :=
      P₀.contMDiffAt.mdifferentiableAt (by simp)
    have Q := (actual_manifold_observable_along_same_piece_has_chart_derivative f
      (knExteriorGenuineObservations P i) s d Pd).unique (D i)
    have L := (kn_actual_full_native_velocity_reads_true_scalar_differentials P (f s) (velocity f s)).2.2.2 i
    exact L.trans Q
  exact Prod.ext (Prod.ext (R 0) (R 1)) (funext (fun i=>R i.succ.succ))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_real_curve_differentiable_from_same_native_observations
#print axioms EMClassification.KNConverse.kn_actual_native_curve_velocity_is_given_by_exact_five_observed_derivatives
