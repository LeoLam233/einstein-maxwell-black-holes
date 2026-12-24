import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_NORM_ACTUAL_SPATIAL_CURVATURE_BUDGET
import TOD2_NORM_ACTUAL_GAUSS_HAMILTONIAN_SPATIAL
import TOD2_NORM_ACTUAL_CODAZZI_FRAME_SLOT_R2

/-! Scalar actual same-cut Gauss and Codazzi rows. Only after
turning both sides into scalar slots do we compute any bound. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1150000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_cut_Gauss_coordinate_exact
    (G : Cov2) (j N : E→F) (h K : SpatialCov2) (x : E)
    (M : MetricConnectionAt G (j x)) (D : OriginalCutGeomGerm G j N h K x)
    (a b c d : Ix3) :
    normLowerCurvature G (j x) (fderiv ℝ j x (endUnitAxis a)) (fderiv ℝ j x (endUnitAxis b))
      (fderiv ℝ j x (endUnitAxis c)) (fderiv ℝ j x (endUnitAxis d))=
      endMatrixPair (h x) (normCutIntrinsicR (normCutIntrinsicGamma h) x
        (endUnitAxis a) (endUnitAxis b) (endUnitAxis c)) (endUnitAxis d)+
      K x b c*K x a d-K x a c*K x b d := by
  let J := fderiv ℝ j x
  let g := chartB G (j x)
  let L := normCutIntrinsicGamma h
  let Q : E→E→E→ℝ := fun y=>endMatrixPair (K y)
  let v := endUnitAxis
  let z := normCutIntrinsicR L x (v a) (v b) (v c)
  have H₀ : g (J z) (J (v d))=endMatrixPair (h x) z (v d) :=
    (norm_cut_true_metric_all_slots G j h x z (v d) D.spatial).symm
  have H₁ (p q : Ix3) : Q x (v p) (v q)=K x p q :=
    norm_original_endMatrixPair_ordinary_axes (K x) p q
  have B := norm_actual_cut_Gauss_Hamiltonian_slots G j N L Q x M
    D.regj D.regN D.regL D.regK D.split D.orthogonal D.normal v a b d c
  change normLowerCurvature G (j x) (J (v a)) (J (v b)) (J (v c)) (J (v d))=
      g (J z) (J (v d))+ Q x (v b) (v c)*Q x (v a) (v d)-Q x (v a) (v c)*Q x (v b) (v d) at B
  exact B.trans (congrArg₂ (· - ·)
    (congrArg₂ (· + ·) H₀ (congrArg₂ (· * ·) (H₁ b c) (H₁ a d)))
    (congrArg₂ (· * ·) (H₁ a c) (H₁ b d)))

theorem norm_original_cut_Codazzi_coordinate_exact
    (G : Cov2) (j N : E→F) (h K : SpatialCov2) (x : E)
    (M : MetricConnectionAt G (j x)) (D : OriginalCutGeomGerm G j N h K x)
    (a b c : Ix3) :
    normLowerCurvature G (j x) (fderiv ℝ j x (endUnitAxis a)) (fderiv ℝ j x (endUnitAxis b))
      (fderiv ℝ j x (endUnitAxis c)) (N x)=
      -normCutCodazziNormal (normCutIntrinsicGamma h) (fun y=>endMatrixPair (K y)) x
        (endUnitAxis a) (endUnitAxis b) (endUnitAxis c) := by
  have H := norm_actual_cut_Codazzi_Hamiltonian_slots G j N (normCutIntrinsicGamma h)
    (fun y=>endMatrixPair (K y)) x M D.regj D.regN D.regL D.regK D.split D.orthogonal D.normal
    endUnitAxis a b c
  exact H

end
end EMClassification
#print axioms EMClassification.norm_original_cut_Gauss_coordinate_exact
#print axioms EMClassification.norm_original_cut_Codazzi_coordinate_exact

