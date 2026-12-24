import GEODESIC_ACTUAL_AFFINE_TIME_SCALE
import TOD6_HORIZON_GENERATOR_ACTUAL_AUGMENTED_TRANSPORT_SOLVE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

def generatorTransportScale (w : ℝ) : GeneratorTransportState →L[ℝ] GeneratorTransportState :=
  ((geodesicStateScale w).comp (ContinuousLinearMap.fst ℝ GeodesicState SpaceTimeModel)).prod
    (ContinuousLinearMap.snd ℝ GeodesicState SpaceTimeModel)

theorem generator_transport_scale_apply (w : ℝ) (q : GeneratorTransportState) :
    generatorTransportScale w q = (geodesicStateScale w q.1,q.2) := rfl

theorem generator_transport_scale_inv (w : ℝ) (hw : w ≠ 0) (q : GeneratorTransportState) :
    generatorTransportScale w (generatorTransportScale w⁻¹ q) = q := by
  rcases q with ⟨⟨x,v⟩,k⟩
  simp only [generator_transport_scale_apply,geodesicStateScale_apply,smul_inv_smul₀ hw]

theorem generator_transport_scale_equation
    (G : Cov2) (w : ℝ) (q : GeneratorTransportState) :
    w • generatorTransportScale w (generatorTransportVector G q) =
      generatorTransportVector G (generatorTransportScale w q) := by
  apply Prod.ext
  · change w • geodesicStateScale w (geodesicField G q.1) =
      geodesicField G (geodesicStateScale w q.1)
    rw [geodesicField_stateScale,map_smul]
  · change w • (-chartGamma G q.1.1 q.1.2 q.2) =
      -chartGamma G q.1.1 (w • q.1.2) q.2
    simp only [map_smul,smul_apply,smul_neg]

theorem generator_transport_rescaled_arc_at
    (G : Cov2) (c : ℝ → GeneratorTransportState) (w s : ℝ)
    (h : HasDerivAt c (generatorTransportVector G (c (w*s))) (w*s)) :
    HasDerivAt (fun t => generatorTransportScale w (c (w*t)))
      (generatorTransportVector G (generatorTransportScale w (c (w*s)))) s := by
  have hw : HasDerivAt (fun t : ℝ => w*t) w s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul w
  have he := (generatorTransportScale w).hasFDerivAt.comp_hasDerivAt s
    (h.scomp s hw)
  rw [map_smul,generator_transport_scale_equation] at he
  exact he

end
end EMClassification
#print axioms EMClassification.generator_transport_scale_inv
#print axioms EMClassification.generator_transport_scale_equation
#print axioms EMClassification.generator_transport_rescaled_arc_at