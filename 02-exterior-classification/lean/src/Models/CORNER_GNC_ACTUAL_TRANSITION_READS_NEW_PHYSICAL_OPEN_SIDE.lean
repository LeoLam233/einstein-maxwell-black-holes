import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_TRANSVERSE_ROOM_OVERLAP_R5
import TOD2_CORNER_GNC_ACTUAL_COMPLETED_METRIC_AFFINE_B_RAYS_R3

/-! The true comparison Exp has the literal new coordinate
endpoint. The newer completed B-line is a genuine affine
normal flight, not an implicit condition on an endpoint map. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem gnc_actual_new_affine_B_line_is_its_own_chosen_unit_arc
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    {O:Set E} {p:E} (x:E) (B:ℝ) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let u:GeodesicState:=(x,B • eAxis 1)
    ∀ A:ActualChartIVP G O p,RegularSpray G O→
      u∈A.domain→(∀t∈Icc (0:ℝ) 1,x+t • (B • eAxis 1)∈O)→
      (∀t∈Icc (0:ℝ) 1,A.unitArc u t=(x+t • (B • eAxis 1),B • eAxis 1))∧
      A.exp u=x+B • eAxis 1 := by
  intro G u A preg uD C
  let c:=fun t:ℝ=>(x+t • (B • eAxis 1),B • eAxis 1)
  have H : TrueGeodesicArc G O c (Icc 0 1) :=
    (gnc_actual_corner_metric_B_ray_same_true_spray κ P f h γ x B O C).1
  have U : TrueGeodesicArc G O (A.unitArc u) (Icc 0 1) := by
    intro t ht
    exact A.unitArc_true uD t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩
  have init : A.unitArc u 0=c 0 := by rw [A.unitArc_zero];simp [u,c]
  have Q := trueGeodesicArc_unique preg U H init
  have hk : (A.unitArc u 1).1=x+B • eAxis 1 := by
    rw [Q (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]
    simp [c]
  exact ⟨Q,by rwa [A.unitArc_one uD] at hk⟩

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_completed_transition_identifies_original_open_point_of_new_affine_lift
    (H:ClassificationInput (M:=M) (S:=S))
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    {Go:Cov2} {O O':Set E} {p p':E}
    (L:ActualCompletedTransverseRoom H Go O) (Ao:ActualChartIVP Go O p)
    (uo:GeodesicState) (uD:uo∈Ao.domain)
    (oldside:∀t∈Ioc (0:ℝ) 1,(Ao.unitArc uo t).1∈L.positive)
    (x:E) (B:ℝ) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let u:GeodesicState:=(x,B • eAxis 1)
    ∀ R:ActualCompletedTransverseRoom H G O',∀ An:ActualChartIVP G O' p',
      RegularSpray G O'→u∈An.domain→
      (∀t∈Icc (0:ℝ) 1,x+t • (B • eAxis 1)∈O')→
      (∀t∈Ioc (0:ℝ) 1,x+t • (B • eAxis 1)∈R.positive)→
      L.launch uo=R.launch u→
      L.originalPoint (Ao.exp uo)=R.originalPoint (x+B • eAxis 1) := by
  intro G u R An reg nd Room Open Launch
  obtain ⟨arc,last⟩:=gnc_actual_new_affine_B_line_is_its_own_chosen_unit_arc κ P f h γ x B An reg nd Room
  have Pn (t:ℝ) (ht:t∈Ioc (0:ℝ) 1) : (An.unitArc u t).1∈R.positive := by
    rw [arc t ⟨ht.1.le,ht.2⟩]
    exact Open t ht
  rw [←last]
  exact ActualCompletedTransverseRoom.two_same_physical_completed_transverse_launches_identify_real_open_points
    L R Ao An uD nd oldside Pn Launch

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_new_affine_B_line_is_its_own_chosen_unit_arc
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_transition_identifies_original_open_point_of_new_affine_lift
