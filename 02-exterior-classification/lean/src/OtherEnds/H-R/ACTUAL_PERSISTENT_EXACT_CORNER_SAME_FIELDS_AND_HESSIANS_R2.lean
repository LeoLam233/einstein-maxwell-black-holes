import TOD6_OTHER_END_ACTUAL_JOINT_PERSISTENT_CORNER_EXACT_FUNCTIONS_AT_MARKED_POINT_R2
import TOD6_OTHER_END_ACTUAL_SAME_D_CORNER_SIGNED_TANGENT_HESSIAN_R7
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- Same chosen corner and same two exact signed functions, with
the physical tangent Hessian identities as well as the Killing lip
annihilation used to read the native two-form rows. -/
theorem OriginalKIDEndContext.other_end_actual_persistent_exact_corner_same_ambient_fields_and_Hessians
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hX : l.point = Q.selectedEnd.ι x)
    (hP : l.point ∈ Q.raw.HplusClosed) (hM : l.point ∈ Q.raw.HminusClosed) :
    let p := Q.selectedEnd.ι x
    let z := extChartAt STModel p p
    let G := coordTensor Q.raw.g p
    ∃ D : Q.raw.OriginalOneSideCornerJetBox p,
      FutureTimelike Q.raw.g Q.raw.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ W₀ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
      IsOpen W₀ ∧ p ∈ W₀ ∧ IsOpen side ∧ p ∈ closure side ∧ side ⊆ Q.raw.outside ∧ l.germ = 𝓝[side] p ∧ (∀ q ∈ W₀, side ∈ originalExteriorSideLabels Q.raw.outside q) ∧
      f z = 0 ∧ g z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧
      fderiv ℝ f z = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
      fderiv ℝ g z = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) ∧
      (∀ u v, fderiv ℝ f z u = 0 → fderiv ℝ f z v = 0 →
        fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (chartGamma G z u v)) ∧
      (∀ u v, fderiv ℝ g z u = 0 → fderiv ℝ g z v = 0 →
        fderiv ℝ (fderiv ℝ g) z u v = fderiv ℝ g z (chartGamma G z u v)) ∧
      let V := OriginalCornerTransversePlane D.axis
      let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      ∀ᶠ y in 𝓝 (0:V),
        let K := Tod4.writtenGenerator Q.raw.flow p (J y)
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) K = 0 ∧
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) K = 0 := by
  intro p z G
  obtain ⟨D,hW,W₀,side,f,g,hW₀,hpW₀,hO,hC,hSub,hSide,hPers,hReadF,hReadG,hF,hG,hCF,hCG,hDF,hDG,hSign,hK⟩ :=
    Q.other_end_actual_transport_persistent_corner_exact_functions_to_marked_point x l hX hP hM
  have hEqF : f = fun q => (1:ℝ)*((D.frame.symm (q-z)).1-D.lowerSpatialContinuation (D.frame.symm (q-z)).2) := by
    funext q
    rw [hReadF,one_mul]
  have hEqG : g = fun q => (-1:ℝ)*((D.frame.symm (q-z)).1-D.upperSpatialContinuation (D.frame.symm (q-z)).2) := by
    funext q
    rw [hReadG]
    ring
  have hFtg := D.other_end_actual_same_D_corner_signed_functions_tangent_hessian 1
    D.lowerSpatialContinuation (by simp)
  have hGtg := D.other_end_actual_same_D_corner_signed_functions_tangent_hessian (-1)
    D.upperSpatialContinuation (by simp)
  refine ⟨D,hW,W₀,side,f,g,hW₀,hpW₀,hO,hC,hSub,hSide,hPers,hF,hG,hCF,hCG,hDF,hDG,hSign,?_,?_,hK⟩
  · intro u v hu hv
    rw [hDF] at hu hv
    rw [hEqF]
    exact hFtg u v hu hv
  · intro u v hu hv
    rw [hDG] at hu hv
    rw [hEqG]
    have hu' : originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) u = 0 :=
      neg_eq_zero.mp hu
    have hv' : originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) v = 0 :=
      neg_eq_zero.mp hv
    exact hGtg u v hu' hv'

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_persistent_exact_corner_same_ambient_fields_and_Hessians
