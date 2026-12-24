import TOD6_OTHER_END_ACTUAL_CUT_HIT_GRAM_DET_TRANSPORT
import NULL_AREA_ACTUAL_LABEL_BEAM_COLUMNS_R5
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR} {s : ℝ}

theorem other_end_same_beam_columns_give_the_original_Cartesian_screen
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (P : ℝ × LabelPlane → SpaceTimeModel) (τ : LabelPlane → ℝ)
    (J : SpaceModel → SpaceTimeModel) (X : LabelPlane → SpaceModel)
    (hq : τ z = s)
    (hP : DifferentiableAt ℝ P (s,z)) (hτ : DifferentiableAt ℝ τ z)
    (hJ : DifferentiableAt ℝ J (X z)) (hX : DifferentiableAt ℝ X z)
    (hWrite : (fun y => P (τ y,y)) =ᶠ[𝓝 z] J ∘ X)
    (B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u)
    (G : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ)
    (hG : ∀ u v, G u v = B (fderiv ℝ J (X z) u) (fderiv ℝ J (X z) v))
    (hCols :
      let V := fun i => fderiv ℝ P (s,z)
        (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      B (V 0) (V 0) = 0 ∧ (∀ i : Fin 2, B (V 0) (V i.succ) = 0) ∧
        canonicalPositionGram H R E.time s E.final
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1)) =
        rayGramDet (B (V 1) (V 1)) (B (V 1) (V 2)) (B (V 2) (V 2))) :
    otherEndGram2 G (fderiv ℝ X z (labelAxis 0)) (fderiv ℝ X z (labelAxis 1)) =
      canonicalPositionGram H R E.time s E.final
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1)) := by
  let V := fun i => fderiv ℝ P (s,z)
    (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
  have h0 : V 0 = fderiv ℝ P (s,z) (1,0) := by
    dsimp only [V]
    rw [rayParameterFrame_time_axis]
  have h1 : V 1 = fderiv ℝ P (s,z) (0,labelAxis 0) := by
    change V (0 : Fin 2).succ = _
    dsimp only [V]
    rw [rayParameterFrame_label_axis]
  have h2 : V 2 = fderiv ℝ P (s,z) (0,labelAxis 1) := by
    change V (1 : Fin 2).succ = _
    dsimp only [V]
    rw [rayParameterFrame_label_axis]
  have hC := hCols.2.2
  change _ = rayGramDet (B (V 1) (V 1)) (B (V 1) (V 2)) (B (V 2) (V 2)) at hC
  have hOrth1 := hCols.2.1 (0 : Fin 2)
  have hOrth2 := hCols.2.1 (1 : Fin 2)
  change B (V 0) (V 1) = 0 at hOrth1
  change B (V 0) (V 2) = 0 at hOrth2
  have hN : B (V 0) (V 0) = 0 := hCols.1
  have hP' : DifferentiableAt ℝ P (τ z,z) := by rwa [hq]
  rw [other_end_actual_cut_hit_gram_determinant_transport P τ J z X hP' hτ hJ hX hWrite
    B hB G hG (V 0) (by rw [hq,h0]) hN (labelAxis 0) (labelAxis 1)
    (by rw [hq,←h1]; exact hOrth1) (by rw [hq,←h2]; exact hOrth2)]
  rw [hq,←h1,←h2,hC]
  unfold otherEndGram2 rayGramDet
  ring

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.other_end_same_beam_columns_give_the_original_Cartesian_screen

