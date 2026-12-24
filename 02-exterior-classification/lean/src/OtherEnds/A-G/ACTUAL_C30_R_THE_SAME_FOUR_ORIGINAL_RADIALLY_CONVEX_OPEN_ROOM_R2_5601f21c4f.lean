import TOD2_CORNER_GNC_ACTUAL_RADIAL_FACTOR_SMOOTH_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
open WedgeEdge

def actualSingleNullCollarRead : SpaceTimeModel→L[ℝ]ℝ×(ℝ×(ℝ×ℝ)):=
  (axisRead 1).prod ((axisRead 0).prod ((axisRead 2).prod (axisRead 3)))

theorem the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart
    (d:ℝ)(pd:0<d)(V:Set (ℝ×(ℝ×ℝ)))(vo:IsOpen V):
    let K:=actualSingleNullCollarRead
    let O:=K ⁻¹' (Ioo (-d) d ×ˢ V)
    (∀i:Ix4,K (eAxis i)=((if i=1 then 1 else 0),((if i=0 then 1 else 0),(if i=2 then 1 else 0,if i=3 then 1 else 0)))) ∧
    (∀z:SpaceTimeModel,∀t:ℝ,K (gncActualRadialSegment z t)=(t*(K z).1,(K z).2)) ∧
      IsOpen O ∧ ∀z∈O,MapsTo (gncActualRadialSegment z) (Icc (0:ℝ) 1) O:=by
  intro K O
  have base(i:Ix4):K (eAxis i)=((if i=1 then 1 else 0),((if i=0 then 1 else 0),(if i=2 then 1 else 0,if i=3 then 1 else 0))):=by
    fin_cases i <;> norm_num [K,actualSingleNullCollarRead,axisRead,eAxis]
  have e1:K (eAxis 1)=((1:ℝ),(0:(ℝ×(ℝ×ℝ)))):=by
    change K (eAxis 1)=((1:ℝ),((0:ℝ),((0:ℝ),(0:ℝ))))
    simpa using base (1:Ix4)
  have cut(z:SpaceTimeModel)(t:ℝ):K (gncActualRadialSegment z t)=(t*(K z).1,(K z).2):=by
    have rad:axisRead 1 z=(K z).1:=rfl
    unfold gncActualRadialSegment gncActualRadialFoot
    rw [map_add,map_sub,map_smul,map_smul,map_smul,e1,rad]
    apply Prod.ext
    · change (K z).1-(K z).1*(1:ℝ)+t*((K z).1*(1:ℝ))=t*(K z).1;ring
    · change (K z).2-(K z).1 • (0:ℝ×(ℝ×ℝ))+t • ((K z).1 • (0:ℝ×(ℝ×ℝ)))=(K z).2
      simp only [smul_zero,sub_zero,add_zero]
  refine ⟨base,cut,(isOpen_Ioo.prod vo).preimage K.continuous,?_⟩
  intro z hz t ht
  change (K (gncActualRadialSegment z t)).1∈Ioo (-d) d ∧ (K (gncActualRadialSegment z t)).2∈V
  rw [cut];refine ⟨?_,hz.2⟩
  rcases le_total 0 (K z).1 with pos|neg
  · exact ⟨(neg_lt_zero.mpr pd).trans_le (mul_nonneg ht.1 pos),(mul_le_of_le_one_left pos ht.2).trans_lt hz.1.2⟩
  · have small:(K z).1≤t*(K z).1:=by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr neg)]
    exact ⟨hz.1.1.trans_le small,(mul_nonpos_of_nonneg_of_nonpos ht.1 neg).trans_lt pd⟩
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart
