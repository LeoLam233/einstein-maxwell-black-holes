import TOD4_S1_ACTUAL_ORIGINAL_NORMAL_ROOM_WITH_SAME_LOCAL_OBSERVER_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Around the original compact event the chosen smooth observer is
future for the actual causal structure on a true open chart. No
extension of that orientation to the entire ambient is needed. -/
theorem ClassificationInput.actualS1_original_future_observer_has_open_native_common_cone_room
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (p : M)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (Vfuture : FutureTimelike H.g H.timeDirection p (V p)) :
    let e := extChartAt STModel p
    let z := e p
    ∃ O : Set SpaceTimeModel,IsOpen O ∧ z∈O ∧ O⊆e.target ∧
      ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p) ∧
      ChartCone (coordTensor H.g p) O (writtenTime V p) ∧
      (∀ y∈O,FutureTimelike H.g H.timeDirection (e.symm y) (V (e.symm y))) ∧
      ContinuousOn (H.originalAuxiliaryNullMetric V p) O ∧
      ∀ y∈O,∀ u : SpaceTimeModel,u≠0→0<H.originalAuxiliaryNullMetric V p y u u := by
  intro e z
  let G := coordTensor H.g p
  let A := chartB G
  let v := writtenTime V p
  let o := writtenTime H.timeDirection p
  let f := fun y=>A y (v y) (v y)
  let g := fun y=>A y (v y) (o y)
  have zT : z∈e.target := e.map_source (mem_extChartAt_source p)
  have AC : ContinuousOn A e.target := (actualChartB_smooth H.g H.g_smooth p).continuousOn
  have VC : ContinuousOn v e.target := fun x X=>(VS p x X).continuousAt.continuousWithinAt
  have C0 := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction
    p (show e.target⊆(extChartAt STModel p).target from Subset.rfl)
  have OC : ContinuousOn o e.target := C0.continuous
  have CF : ContinuousOn f e.target := (AC.clm_apply VC).clm_apply VC
  have CG : ContinuousOn g e.target := (AC.clm_apply VC).clm_apply OC
  have FF (y : SpaceTimeModel) (Y : y∈e.target) :
      f y=H.g (e.symm y) (V (e.symm y)) (V (e.symm y)) :=
    (chartB_physical H.g p y _ _).trans (physicalPairing_inverse_chart H.g p y Y _ _)
  have GG (y : SpaceTimeModel) (Y : y∈e.target) :
      g y=H.g (e.symm y) (V (e.symm y)) (H.timeDirection (e.symm y)) :=
    (chartB_physical H.g p y _ _).trans (physicalPairing_inverse_chart H.g p y Y _ _)
  have fZ : f z<0 := by rw [FF z zT,e.left_inv (mem_extChartAt_source p)]; exact Vfuture.1
  have gZ : g z<0 := by rw [GG z zT,e.left_inv (mem_extChartAt_source p)]; exact Vfuture.2
  let O := e.target∩f⁻¹'(Iio (0:ℝ))∩g⁻¹'(Iio (0:ℝ))
  have OF : IsOpen (e.target∩f⁻¹'(Iio (0:ℝ))) :=
    CF.isOpen_inter_preimage (isOpen_extChartAt_target p) isOpen_Iio
  have Oo : IsOpen O := (CG.mono inter_subset_left).isOpen_inter_preimage OF isOpen_Iio
  have zo : z∈O := ⟨⟨zT,fZ⟩,gZ⟩
  have sub : O⊆e.target := fun y Y=>Y.1.1
  have Vroom (y : SpaceTimeModel) (Y : y∈O) :
      FutureTimelike H.g H.timeDirection (e.symm y) (V (e.symm y)) :=
    ⟨(FF y (sub Y)) ▸ Y.1.2,(GG y (sub Y)) ▸ Y.2⟩
  have C := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p sub
  have CV := actual_chart_cone_with_local_observer H.g H.g_smooth H.lorentz V p sub
    (VC.mono sub) (fun y Y=>(Vroom y Y).1)
  have AUX : ContinuousOn (H.originalAuxiliaryNullMetric V p) O := by
    intro y Y
    have J := H.original_auxiliary_metric_smooth_at_actual_observer_point V VS (Vroom y Y).1
      p (e.map_target (sub Y))
    rw [e.right_inv (sub Y)] at J
    exact J.continuousAt.continuousWithinAt
  exact ⟨O,Oo,zo,sub,C,CV,Vroom,AUX,fun y Y u U=>horizon_auxiliary_observer_form_pos CV Y u U⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_future_observer_has_open_native_common_cone_room
