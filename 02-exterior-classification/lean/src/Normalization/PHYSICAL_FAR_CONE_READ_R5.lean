import TOD2_NORM_FRAME_RAISE_TRANSPORT_PRICE_R4
import TOD2_NORM_MOVING_CONE_LIMIT_R2
import DOC_ACTUAL_FAR_NORMAL_TIME_SIGN_R2

/-! Read the physical future cone in the ORIGINAL h-frame.
Its sign is not inferred from the eventually flat components. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 4600000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normTrueFrameUpper (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N W : F) : F :=
  WithLp.toLp 2 (Fin.cases (-chartB G (j x) W N)
    (fun i=>normCutRaisedTangential G j h x W i))

theorem norm_true_written_frame_quadratic (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N W : F)
    (M : MetricConnectionAt G (j x)) (unit : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) :
    normActualMovingFrameQuadratic (h x) (normTrueFrameUpper G j h x N W)=chartB G (j x) W W := by
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  let v := normCutRaisedTangential G j h x W
  let c := -g W N
  have e : W=c • N+J v := norm_original_frame_raise_actual_components G j h x N W M unit orth eh inv
  have q : normActualMovingFrameQuadratic (h x) (normTrueFrameUpper G j h x N W)=
      -c*c+endMatrixPair (h x) v v := rfl
  rw [q,norm_cut_true_metric_all_slots G j h x v v eh]
  have n : g (J v) N=0 := (M.symm _ _).trans (orth v)
  have n1 : g N (J v)=0 := orth v
  have n2 : g N N= -1 := unit
  change -c*c+g (J v) (J v)=g W W
  calc
    _ = g (c • N+J v) (c • N+J v) := by
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,n2,n1,n,mul_zero,add_zero,zero_add]
      ring
    _ = _ := congrArg₂ (fun u v=>g u v) e.symm e.symm

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_end_Killing_future_moving_frame
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source)
    (inv : IsUnit (H.endMetric x).det) :
    let j := H.endMap p
    let G := coordTensor H.g p
    let N := H.normOriginalEndNormalWritten p x
    let W := chartForward p (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x))
    let U := normTrueFrameUpper G j H.endMetric x N W
    0<U 0 ∧ normActualMovingFrameQuadratic (H.endMetric x) U<0 := by
  intro j G N W U
  have target : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have M := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (j x) target
  obtain ⟨n,O⟩ := H.norm_same_written_end_normal_unit_and_ortho p hx hp
  constructor
  · change 0 < -chartB G (j x) W N
    have eq : chartB G (j x) W N=
        H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.selectedEnd.normal x) :=
      H.chartPair p hp (H.T (H.selectedEnd.ι x)) (H.selectedEnd.normal x)
    rw [eq]
    exact H.actualFarNormalTimeCoeff_pos x hx
  · have eq : chartB G (j x) W W=
        H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x)) :=
      H.chartPair p hp (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x))
    rw [norm_true_written_frame_quadratic G j H.endMetric x N W M n O
      (Filter.Eventually.self_of_nhds (H.endMetric_germ p hx hp)) inv,eq]
    exact (H.future_tail x hx).1

end
end EMClassification
#print axioms EMClassification.norm_true_written_frame_quadratic
#print axioms EMClassification.ClassificationInput.norm_actual_end_Killing_future_moving_frame

