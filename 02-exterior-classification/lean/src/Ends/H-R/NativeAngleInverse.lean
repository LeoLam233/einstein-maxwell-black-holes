import C30RSeatEndsPhysicalChartLift
import C30RSeatEndsStationaryMaterialGaussianRoom
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- The angular label need not have global coordinates: the original
angular chart and native spacetime chart turn each true written inverse
on the reference sheet into a local open inverse of the SAME physical
map on the product of the actual angular surface and the two times. -/
theorem the_genuine_written_inverse_at_each_ordinary_material_angle_is_a_true_local_open_inverse_on_the_whole_native_product_not_a_change_of_angular_label
    {M C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
    (J:ℝ×(ℝ×C)→M)(t:ℝ)(y:C)(p:M):
    let e:=chartAt (ℝ×ℝ) y;let x:=(t,e y);let E:=ℝ×(ℝ×ℝ)
    let a:=extChartAt STModel p;let z:=fun w:ℝ×E=>(w.1,(w.2.1,e.symm w.2.2))
    (∀ᶠ v:ℝ×E in 𝓝 (0,x),J (z v)∈a.source)→
    (∃G:OpenPartialHomeomorph (ℝ×E) SpaceTimeModel,((0:ℝ),x)∈G.source ∧ G=ᶠ[𝓝 (0,x)] (fun w=>a (J (z w))))→
    ∃L:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈L.source ∧
      J=ᶠ[𝓝 ((0:ℝ),(t,y))] L:=by
  intro e x E a z written
  rintro ⟨G,gx,same⟩
  let f:=OpenPartialHomeomorph.refl ℝ
  let A:=f.prod (f.prod e)
  let B:=chartAt SpaceTimeModel p
  let o:=((0:ℝ),(t,y))
  have ey:y∈e.source:=mem_chart_source _ _
  have ao:o∈A.source:=⟨trivial,trivial,ey⟩
  have eg:∀u:M,a u=B u:=fun _=>rfl
  have domain:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 o,J w∈B.source:=by
    have map:Tendsto A (𝓝 o) (𝓝 ((0:ℝ),x)):=(A.continuousAt ao).tendsto
    filter_upwards [map.eventually written,A.open_source.mem_nhds ao] with w hw inside
    have inv:z (A w)=w:=A.left_inv inside
    have b:J (z (A w))∈B.source:=by simpa only [a,B,extChartAt_source] using hw
    rwa [inv] at b
  apply a_true_written_spacetime_inverse_in_one_original_angle_room_is_a_native_local_inverse_of_the_actual_material_tube J o A B G ao gx domain
  filter_upwards [same] with w hw
  exact hw.trans (eg _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_written_inverse_at_each_ordinary_material_angle_is_a_true_local_open_inverse_on_the_whole_native_product_not_a_change_of_angular_label
