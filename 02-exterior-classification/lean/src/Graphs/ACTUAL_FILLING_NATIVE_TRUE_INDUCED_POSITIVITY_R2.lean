import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADAPTED_SPATIAL_POSITIVE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_GRAPH_INDUCED_ATLAS
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_PRESSURE_TRANSPORT_R3

/-! Freeze the original ambient Lorentz writing at the same
point on the same graph, and shear its orthonormal frame by
the actual slope. Both h and h⁻¹ are physically positive. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFillingHeightMatrixApply (C : R4) (u : SpaceTimeModel) : SpaceTimeModel :=
  WithLp.toLp 2 (C.mulVec fun i=>u i)

theorem actualFilling_matrix_pair_same_congruence
    (C G : R4) (u v : SpaceTimeModel) :
    actualFillingPair4 (C.transpose*G*C) u v=
      actualFillingPair4 G (actualFillingHeightMatrixApply C u) (actualFillingHeightMatrixApply C v) := by
  change ((C.transpose*G*C).mulVec (fun i=>u i)) ⬝ᵥ (fun i=>v i)=
    (G.mulVec (C.mulVec (fun i=>u i))) ⬝ᵥ (C.mulVec (fun i=>v i))
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,actualFilling_dot_pair_transpose_vector]

theorem actualFilling_adapted_height_frame_from_same_original_Lorentz
    (G : R4) (a : Ix3→ℝ) (J : SpaceTimeModel→SpaceTimeModel)
    (Ji : Injective J) (J₀ : J 0=0)
    (R : ∀ u v,actualFillingPair4 G u v=graphMinkowskiPair (J u) (J v)) :
    let F := J∘actualFillingHeightMatrixApply (actualFillingHeightShear a)
    Injective F ∧ F 0=0 ∧
      ∀ u v,actualFillingPair4 (actualFillingGraphShearedMetric G a) u v=graphMinkowskiPair (F u) (F v) := by
  intro F
  let T := actualFillingGraphTimeDirection
  let w := actualFillingGraphSlopeCovector a
  let C := actualFillingHeightShear a
  let B := actualRankB T w
  have z : (∑ i : Ix4,T i*w i)=1-1 := by
    simp [T,w,actualFillingGraphTimeDirection,actualFillingGraphSlopeCovector]
  have BC : B*C=1 := actual_rank_left_inverse T w 1 one_ne_zero z
  have inv (u : SpaceTimeModel) : actualFillingHeightMatrixApply B (actualFillingHeightMatrixApply C u)=u := by
    apply PiLp.ext
    intro i
    change (B.mulVec (C.mulVec (fun j=>u j))) i=u i
    rw [Matrix.mulVec_mulVec,BC,Matrix.one_mulVec]
  refine ⟨Ji.comp (Function.LeftInverse.injective inv),?_,?_⟩
  · change J (actualFillingHeightMatrixApply C 0)=0
    have A : actualFillingHeightMatrixApply C 0=0 := by
      apply PiLp.ext
      intro i
      change (C.mulVec (0 : Ix4→ℝ)) i=(0:ℝ)
      rw [Matrix.mulVec_zero,Pi.zero_apply]
    rw [A,J₀]
  · intro u v
    change actualFillingPair4 (1 • (C.transpose*G*C)) u v=_
    rw [one_smul,actualFilling_matrix_pair_same_congruence,R]
    rfl

variable {B : Type*} [TopologicalSpace B]

theorem ActualFillingC2RegisteredGraphData.written_induced_metric_and_inverse_physically_positive
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jread : ∀ u v,actualFillingPair4 (U.G p (U.read p y)) u v=graphMinkowskiPair (J u) (J v))
    (S : (U.G p (U.read p y)).transpose=U.G p (U.read p y)) :
    let H := U.writtenInducedMetric p y
    (∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,H i j*v j*v i)) ∧
      (∀ i j,H⁻¹ i j=H⁻¹ j i) ∧
      ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,H⁻¹ i j*v j*v i) := by
  intro H
  let G := U.G p (U.read p y)
  let a := U.slope p (U.read p y)
  let C := actualFillingHeightShear a
  let K := actualFillingGraphShearedMetric G a
  let L := (J : SpaceTimeModel→SpaceTimeModel)∘actualFillingHeightMatrixApply C
  have Ldata := actualFilling_adapted_height_frame_from_same_original_Lorentz G a (J : SpaceTimeModel→SpaceTimeModel)
    J.injective (map_zero J) Jread
  change Injective L ∧ L 0=0 ∧
    (∀ u v,actualFillingPair4 K u v=graphMinkowskiPair (L u) (L v)) at Ldata
  have gI : IsUnit G.det := isUnit_iff_ne_zero.mpr (U.negative p y Y).ne
  have kR : K.det=G.det := (actualFilling_graph_shear_pressure_no_rescale G a gI).1
  have kI : IsUnit K.det := kR.symm ▸ gI
  have hI : IsUnit H.det := by
    change IsUnit (U.writtenInducedMetric p y).det
    rw [U.written_induced_det_is_same_pressure p y Y]
    exact isUnit_iff_ne_zero.mpr (mul_pos (neg_pos.mpr (U.negative p y Y)) (U.pressure p y Y)).ne'
  have pr : 0< -(K⁻¹ 0 0) := by
    rw [(actualFilling_actual_graph_shear_inverse_physical_slots G a gI (U.inverseSymmetric p y Y)).1]
    have P := U.pressure p y Y
    change 0<0-G⁻¹ 0 0+2*(∑ k : Ix3,G⁻¹ 0 k.succ*a k)-
      (∑ i : Ix3,∑ j : Ix3,G⁻¹ i.succ j.succ*a i*a j) at P
    linarith only [P]
  have HP : ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,H i j*v j*v i) :=
    actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal K kI pr L Ldata.1 Ldata.2.1 Ldata.2.2
  have KS : K.transpose=K := by
    change (1 • (C.transpose*G*C)).transpose=1 • (C.transpose*G*C)
    rw [one_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,S]
    rw [Matrix.mul_assoc]
  have HS : H.transpose=H := by
    ext i j
    exact congrArg (fun M : R4=>M i.succ j.succ) KS
  exact ⟨HP,actualFilling_same_induced_inverse_symmetric_positive H hI HS HP⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_matrix_pair_same_congruence
#print axioms EMClassification.Tod4.actualFilling_adapted_height_frame_from_same_original_Lorentz
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.written_induced_metric_and_inverse_physically_positive
