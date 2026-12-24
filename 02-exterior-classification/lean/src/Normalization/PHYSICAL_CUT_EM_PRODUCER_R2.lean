import TOD2_NORM_ORIGINAL_ADAPTED_FRAME_R4
import TOD2_NORM_ACTUAL_CUT_SHAPE_R2

/-! Supply the actual Einstein–Maxwell tensor on the original
cut, including alternation in the chosen chart. The historical
Hamiltonian interface does not get an independent Faraday matrix. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3650

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
theorem norm_coordTensor_actual_skew_of_alternating
    (W : MetricField M) (alt : IsAlternating W) (p : M) (x : SpaceTimeModel) (i j : Ix4) :
    coordTensor W p x i j= -coordTensor W p x j i := by
  let e := extChartAt STModel p
  let D := mfderiv STModel STModel e.symm x
  let u := D (eAxis i)
  let v := D (eAxis j)
  have h := alt (e.symm x) (u+v)
  have uu := alt (e.symm x) u
  have vv := alt (e.symm x) v
  change W (e.symm x) u v= -W (e.symm x) v u
  simp only [map_add,add_apply,uu,vv,zero_add,add_zero] at h
  linarith only [h]

theorem ClassificationInput.norm_actual_cut_ambient_EM_same_tensor
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceModel)
    (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) :
    let G := coordTensor H.g p
    let FF := coordTensor H.F p
    let y := H.endMap p x
    EinsteinMaxwellAt G FF y ∧ (∀i j,FF y i j= -FF y j i) := by
  intro G FF y
  have h : y∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  exact ⟨H.equations p y h,norm_coordTensor_actual_skew_of_alternating H.F H.F_alt p y⟩

theorem ClassificationInput.norm_actual_cut_shape_symm
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceModel)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source)
    (i j : Ix3) :
    H.endSecond x i j=H.endSecond x j i := by
  let z := H.endMap p x
  have ht : z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have c := actualMetricConnectionAt H.g H.g_smooth H.lorentz p z ht
  have s := norm_cut_real_ambient_second_symm (coordTensor H.g p) (H.endMap p) x
    (endUnitAxis i) (endUnitAxis j) c (H.endMap_smooth p hx hp)
  rw [H.norm_original_end_second_form_same_chart p hx hp i j,
    H.norm_original_end_second_form_same_chart p hx hp j i,s]

end
end EMClassification
#print axioms EMClassification.norm_coordTensor_actual_skew_of_alternating
#print axioms EMClassification.ClassificationInput.norm_actual_cut_ambient_EM_same_tensor
#print axioms EMClassification.ClassificationInput.norm_actual_cut_shape_symm
