import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

/-! The physical shape gauge also is independent of the ambient written
metric room. Here the covariant acceleration, not the bare Hessian, is
pushed by the same genuine metric rechart which pushes the actual normal.
No new metric, ambient connection, or normal is prescribed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

theorem kn_actual_the_same_original_ambient_metric_rechart_pushes_both_tangent_slots_of_the_real_immersion_acceleration
    (G G' : Cov2) (j : SpaceModel → SpaceTimeModel) (F : SpaceTimeModel → SpaceTimeModel)
    (x a b : SpaceModel) (jC : ContDiffAt ℝ 2 j x) (FC : ContDiffAt ℝ 2 F (j x))
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ F (j y))
    (conn : ConnectionMap G G' F (j x)) :
    immersionSecond G' (F∘j) x a b=(fderiv ℝ F (j x)) (immersionSecond G j x a b) := by
  let J := fderiv ℝ j x
  let L := fderiv ℝ F (j x)
  have dL : DifferentiableAt ℝ (fderiv ℝ F) (j x) :=
    ((FC.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    ((jC.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  have D (u : SpaceModel) : fderiv ℝ (F∘j) x u=L (J u) :=
    congrArg (fun P : SpaceModel→L[ℝ]SpaceTimeModel=>P u)
      (near.self_of_nhds.2.hasFDerivAt.comp x near.self_of_nhds.1.hasFDerivAt).fderiv
  have djB : DifferentiableAt ℝ (fun y=>fderiv ℝ j y b) x :=
    dJ.clm_apply (differentiableAt_const b)
  have localF : (fun y=>fderiv ℝ (F∘j) y b)=ᶠ[𝓝 x]
      (fun y=>fderiv ℝ F (j y) (fderiv ℝ j y b)) :=
    near.mono (fun y Y=>congrArg (fun P : SpaceModel→L[ℝ]SpaceTimeModel=>P b)
      (Y.2.hasFDerivAt.comp y Y.1.hasFDerivAt).fderiv)
  have full := ((dL.hasFDerivAt.comp x near.self_of_nhds.1.hasFDerivAt).clm_apply djB.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>fderiv ℝ F (j y) (fderiv ℝ j y b)) x=_ at full
  have pair : fderiv ℝ (fun y=>fderiv ℝ (F∘j) y b) x a=
      L (fderiv ℝ (fun y=>fderiv ℝ j y b) x a) +
      (fderiv ℝ (fderiv ℝ F) (j x)) (J a) (J b) := by
    rw [localF.fderiv_eq,full] <;>
      simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,
        ContinuousLinearMap.flip_apply] <;> rfl
  have crop {k : SpaceModel→SpaceTimeModel} (h : DifferentiableAt ℝ (fderiv ℝ k) x) :
      fderiv ℝ (fun y=>fderiv ℝ k y b) x a=(fderiv ℝ (fderiv ℝ k) x a) b := by
    rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=b) x)).fderiv]
    simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  have tail : DifferentiableAt ℝ (fderiv ℝ (F∘j)) x :=
    (((FC.comp x jC).fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  rw [crop dJ,crop tail] at pair
  rw [immersionSecond_apply,immersionSecond_apply,D a,D b]
  change (fderiv ℝ (fderiv ℝ (F∘j)) x a) b +
      chartGamma G' (F (j x)) (L (J a)) (L (J b)) =
    L ((fderiv ℝ (fderiv ℝ j) x a) b + chartGamma G (j x) (J a) (J b))
  rw [pair,add_assoc,conn (J a) (J b),map_add]

theorem kn_actual_the_actual_ambient_isometry_and_its_original_connection_transport_keep_the_same_induced_maximal_gauge_with_its_pushed_true_normal
    (G G' : Cov2) (j n : SpaceModel → SpaceTimeModel) (F : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceModel) (jC : ContDiffAt ℝ 2 j x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ F (j y))
    (isometric : WrittenIsometryAt G G' F (j x)) (conn : ConnectionMap G G' F (j x)) :
    let n' := fun y=>fderiv ℝ F (j y) (n y)
    actualGraphImmersionMaximalGauge G' (F∘j) n' x=actualGraphImmersionMaximalGauge G j n x := by
  intro n'
  have D (u : SpaceModel) : fderiv ℝ (F∘j) x u=fderiv ℝ F (j x) (fderiv ℝ j x u) :=
    congrArg (fun P : SpaceModel→L[ℝ]SpaceTimeModel=>P u)
      (near.self_of_nhds.2.hasFDerivAt.comp x near.self_of_nhds.1.hasFDerivAt).fderiv
  have h : actualGraphImmersionNativeH G' (F∘j) x=actualGraphImmersionNativeH G j x := by
    ext i k
    unfold actualGraphImmersionNativeH immersionMetric
    rw [D,D]
    exact isometric.pair _ _
  have k : actualGraphImmersionNativeK G' (F∘j) n' x=actualGraphImmersionNativeK G j n x := by
    ext i k
    change -chartB G' (F (j x)) (fderiv ℝ F (j x) (n x))
      (immersionSecond G' (F∘j) x (endUnitAxis i) (endUnitAxis k)) =
      -chartB G (j x) (n x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis k))
    rw [kn_actual_the_same_original_ambient_metric_rechart_pushes_both_tangent_slots_of_the_real_immersion_acceleration
      G G' j F x (endUnitAxis i) (endUnitAxis k) jC isometric.smooth near conn]
    exact congrArg Neg.neg (isometric.pair _ _)
  unfold actualGraphImmersionMaximalGauge
  rw [h,k]

#print axioms kn_actual_the_same_original_ambient_metric_rechart_pushes_both_tangent_slots_of_the_real_immersion_acceleration
#print axioms kn_actual_the_actual_ambient_isometry_and_its_original_connection_transport_keep_the_same_induced_maximal_gauge_with_its_pushed_true_normal
end
end EMClassification.Tod3.Recovery
