import TOD4_TOD5_S1_ACTUAL_ORDINARY_NULL_FACE_HEIGHT_TRUE_FUTURE_CONORMAL_R2
import TOD4_TOD5_S1_ACTUAL_NATIVE_VERTICAL_IS_TRUE_TIMELIKE_PIECE_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 980000 in
/-- Both ordinary faces of the same original visible positive
wedge interval supply the true weak conormal tests. The midpoint
is physically in D and the two vertical pieces in the original
metric supply the true chronological tags of these actual faces. -/
theorem ClassificationInput.actualS1_same_native_positive_wedge_faces_pay_both_true_conormal_tests
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (A : (ℝ × SpaceModel)≃L[ℝ]SpaceTimeModel) (z : SpaceTimeModel)
    (U : Set (SpaceModel × ℝ)) (Uo : IsOpen U) (lo hi : SpaceModel→ℝ) (x : SpaceModel)
    (Ls : DifferentiableAt ℝ lo x) (Hs : DifferentiableAt ℝ hi x) (gap : lo x<hi x)
    (read : ∀ y∈U,let p := (extChartAt STModel q).symm (z+A (y.2,y.1))
      (p∈H.outside ↔ lo y.1<y.2∧y.2<hi y.1) ∧
      (p∈H.HplusClosed ↔ y.2=hi y.1) ∧ (p∈H.HminusClosed ↔ y.2=lo y.1))
    (C : ∀ y∈U,z+A (y.2,y.1)∈(extChartAt STModel q).target)
    (line : ∀ y : SpaceModel,∀ a b : ℝ,(y,a)∈U→(y,b)∈U→Icc a b⊆{t : ℝ | (y,t)∈U})
    (V : ∀ y∈U,ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q)
      (z+A (y.2,y.1)) (A (1,0)))
    (Lo : (x,lo x)∈U) (Hi : (x,hi x)∈U) :
    ∀ v : ℝ×SpaceModel,
      (ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q) (z+A (lo x,x)) (A v)→
        0≤v.1-fderiv ℝ lo x v.2) ∧
      (ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q) (z+A (hi x,x)) (A v)→
        0≤v.1-fderiv ℝ hi x v.2) := by
  let G := coordTensor H.g q
  let T := writtenTime H.timeDirection q
  let vL := z+A (lo x,x)
  let vH := z+A (hi x,x)
  let kL := chartGradient G (normWedgeConormal A lo x) vL
  let kH := chartGradient G (normWedgeConormal A hi x) vH
  have LM : lo x<(lo x+hi x)/2 := by linarith only [gap]
  have MH : (lo x+hi x)/2<hi x := by linarith only [gap]
  have Mid : (x,(lo x+hi x)/2)∈U := line x _ _ Lo Hi ⟨LM.le,MH.le⟩
  have Vert (s t : ℝ) (y : SpaceModel) (S0 : (y,s)∈U) (T0 : (y,t)∈U) (st : s<t) :
      TimelikePiece H.g H.timeDirection ((extChartAt STModel q).symm (z+A (s,y)))
        ((extChartAt STModel q).symm (z+A (t,y))) := by
    apply H.actualS1_future_vertical_in_native_chart_is_actual_timelike_piece q A z y s t st
    intro r R
    have J := line y s t S0 T0 R
    exact ⟨C (y,r) J,V (y,r) J⟩
  have Null : chartB G vH kH kH=0 ∧ chartB G vL kL kL=0 :=
    H.actual_wedge_same_original_height_conormals_null_at_gap q A z U Uo hi lo x Hs Ls gap
      Lo Hi Mid C read Vert
  have CL : vL∈(extChartAt STModel q).target := C (x,lo x) Lo
  have CH : vH∈(extChartAt STModel q).target := C (x,hi x) Hi
  have VL : ChartTimelike G T vL (A (1,0)) := V (x,lo x) Lo
  have VH : ChartTimelike G T vH (A (1,0)) := V (x,hi x) Hi
  have L : ∀ v : ℝ×SpaceModel,ChartTimelike G T vL (A v)→0≤v.1-fderiv ℝ lo x v.2 :=
    H.actualS1_same_native_null_height_conormal_nonnegative_on_true_future q A lo x vL CL VL Null.2
  have H' : ∀ v : ℝ×SpaceModel,ChartTimelike G T vH (A v)→0≤v.1-fderiv ℝ hi x v.2 :=
    H.actualS1_same_native_null_height_conormal_nonnegative_on_true_future q A hi x vH CH VH Null.1
  exact fun v=>⟨L v,H' v⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_positive_wedge_faces_pay_both_true_conormal_tests
