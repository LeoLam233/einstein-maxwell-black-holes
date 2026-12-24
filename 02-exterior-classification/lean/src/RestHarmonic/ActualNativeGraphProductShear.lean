import integration_tod3.RestActualNativeProductCoordinates
import integration_tod3.RestActualNativeProductAdaptChain

/-! An actual graph over the true orbit product recovers one new global
product by translating each real orbit by the graph's actual height.
The reset clock and all local fitted coordinates refer to that graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def restMassActualOriginalGraphOrbitShear (u : Y→ℝ) : (ℝ×Y)≃(ℝ×Y) where
  toFun := fun (t,q)=>(t+u q,q)
  invFun := fun (t,q)=>(t-u q,q)
  left_inv := fun _p=>Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv := fun _p=>Prod.ext (sub_add_cancel _ _) rfl

def restMassActualOriginalGraphGlobalProduct (W : ℝ×Y≃H.actualOutsideOpen)
    (u : Y→ℝ) : ℝ×Y≃H.actualOutsideOpen :=
  (restMassActualOriginalGraphOrbitShear u).trans W

theorem rest_mass_actual_original_graph_global_product_smooth_both_ways
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm) :
    let E := restMassActualOriginalGraphGlobalProduct W u
    ContMDiff (RModel.prod CutModel) STModel ∞ E ∧
      ContMDiff STModel (RModel.prod CutModel) ∞ E.symm := by
  let I := RModel.prod CutModel
  let E := restMassActualOriginalGraphOrbitShear u
  have a : ContMDiff I RModel ∞ (Prod.fst : ℝ×Y→ℝ) := contMDiff_fst
  have b : ContMDiff I CutModel ∞ (Prod.snd : ℝ×Y→Y) := contMDiff_snd
  have d : ContMDiff I RModel ∞ (u ∘ Prod.snd) := uC.comp b
  have e : ContMDiff I I ∞ E := (a.add d).prodMk b
  have i : ContMDiff I I ∞ E.symm := (a.sub d).prodMk b
  exact ⟨WC.comp e,i.comp WI⟩

omit [TopologicalSpace Y] [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_graph_global_product_has_same_flow
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val)
    (t : ℝ) (q : Y) :
    let E := restMassActualOriginalGraphGlobalProduct W u
    (E (t,q)).val=H.flow.eval t (E (0,q)).val := by
  change (W (t+u q,q)).val=H.flow.eval t (W (0+u q,q)).val
  rw [zero_add,flow (t+u q),flow (u q),H.flow.add]

omit [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_graph_global_product_reads_true_local_time_shear
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (c0 : c≠0) (z : SpaceTimeModel) :
    let v := fun y=>c⁻¹*u (e.symm y)
    restMassActualProductChartRead (restMassActualOriginalGraphGlobalProduct W u) e c z=
      restMassActualProductChartRead W e c (restActualGraphTimeShear v z) := by
  let v := fun y=>c⁻¹*u (e.symm y)
  let y := restActualGraphProjection z
  let q := e.symm y
  have x0 : restActualGraphTimeShear v z 0=z 0+v y := by
    change z 0+v y*(1:ℝ)=z 0+v y
    rw [mul_one]
  have p0 : restActualGraphProjection (restActualGraphTimeShear v z)=y :=
    rest_mass_actual_graph_time_shear_keeps_true_spatial_projection v z
  change W (c*z 0+u q,q)=W (c*restActualGraphTimeShear v z 0,e.symm (restActualGraphProjection
    (restActualGraphTimeShear v z)))
  rw [x0,p0,mul_add]
  have k : c*v y=u q := by
    unfold v q
    rw [←mul_assoc,mul_inv_cancel₀ c0,one_mul]
  rw [k]

omit [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_graph_global_product_true_thin_section
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (x : SpaceModel) :
    restMassActualProductChartRead (restMassActualOriginalGraphGlobalProduct W u) e c
      (restTimeWrittenSlice 0 x)=W (u (e.symm x),e.symm x) := by
  unfold restMassActualProductChartRead
  rw [(rest_time_written_slice_reads _ _ (0:Ix3)).1,rest_actual_graph_projection_slice,mul_zero]
  change W (0+u (e.symm x),e.symm x)=W (u (e.symm x),e.symm x)
  rw [zero_add]

#print axioms rest_mass_actual_original_graph_global_product_smooth_both_ways
#print axioms rest_mass_actual_graph_global_product_has_same_flow
#print axioms rest_mass_actual_graph_global_product_reads_true_local_time_shear
#print axioms rest_mass_actual_graph_global_product_true_thin_section
end
end EMClassification.Tod3.RestHarmonic
