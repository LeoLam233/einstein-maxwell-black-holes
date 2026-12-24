import TOD6_HORIZON_AFFINE_BOX_COMPRESSED_SCREEN
import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_PROJECTED_BEAM_AXES_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Collapsing the null coordinate at fixed label is exactly the
same map for every generator time in the true affine parameters. -/
theorem horizon_screen_collapse_affine_time
    (t s : ℝ) (y : LabelPlane) :
    horizonScreenCompression 0 (rayParameterFrame (t,y)) =
      horizonScreenCompression 0 (rayParameterFrame (s,y)) := by
  have hAxis : rayParameterFrame (1,0) = nullAreaWrittenAxis 0 := by
    calc
      rayParameterFrame (1,0) = (EuclideanSpace.basisFun (Fin 3) ℝ) 0 := by
        rw [← rayParameterFrame_time_axis,rayParameterFrame.apply_symm_apply]
      _ = nullAreaWrittenAxis 0 := by rw [EuclideanSpace.basisFun_apply]; rfl
  have hIn : (t,y) = (s,y)+(t-s) • ((1:ℝ), (0:LabelPlane)) := by
    apply Prod.ext
    · change t = s+(t-s)*1
      ring
    · change y = y+(t-s) • (0:LabelPlane)
      simp
  calc
    _ = horizonScreenCompression 0 (rayParameterFrame (s,y)+(t-s) • nullAreaWrittenAxis 0) := by
      conv_lhs => rw [hIn]
      rw [map_add,map_smul,hAxis]
    _ = _ := horizon_screenCompression_zero_shift _ _

/-- The determinant of the two true target screen slots, in the
same affine box, is independent of the generator parameter.
The equality is read from the compressed source metric, not from a
separate assumed variation of the screen areas. -/
theorem horizon_affine_screen_determinant_time_independent
    (G G' : Cov2) (j W : SpaceModel → SpaceTimeModel)
    (t s : ℝ) (y : LabelPlane) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let R := horizonScreenCompression 0
    let c := rayParameterFrame (t,y)
    let d := rayParameterFrame (s,y)
    let Wm := fun x i k => immersionMetric G' W x (Q i) (Q k)
    (∀ a b, immersionMetric G' W c a b = immersionMetric G j (R c) (R a) (R b)) →
    (∀ a b, immersionMetric G' W d a b = immersionMetric G j (R d) (R a) (R b)) →
    rayGramDet (Wm c 1 1) (Wm c 1 2) (Wm c 2 2) =
      rayGramDet (Wm d 1 1) (Wm d 1 2) (Wm d 2 2) := by
  dsimp only
  intro hc hd
  simp only [hc,hd,horizon_screen_collapse_affine_time t s y]

end
end EMClassification
#print axioms EMClassification.horizon_screen_collapse_affine_time
#print axioms EMClassification.horizon_affine_screen_determinant_time_independent