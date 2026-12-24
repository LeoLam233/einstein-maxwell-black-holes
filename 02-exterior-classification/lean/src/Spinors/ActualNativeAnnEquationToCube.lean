import integration_tod3.SpinActualNativeCubeTestTransport
import integration_tod3.SpinActualNativeDiracMetricGerm
import integration_tod3.SpinActualPhysicalCubeSpinCoefficients
import integration_tod3.SpinActualNativeFormalSymmetry

/-! Move the original weighted distributional equation onto the
same product chart used in the real Galerkin argument. Actual test
support, density and Dirac symbol are all preserved; the local
positive metric extension only acts outside a true test. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualCubeImageOpen (Ω : Set SpaceModel) (O : IsOpen Ω) : Opens CubePoint :=
  ⟨actualSpaceCubeCL.symm ⁻¹' Ω,O.preimage actualSpaceCubeCL.symm.continuous⟩

theorem actual_native_spin_ann_equation_transfers_cube
    (Ω U : Set SpaceModel) (Uo : IsOpen U) (UΩ : U⊆Ω) (h g : SpatialCov2) (same : EqOn h g U)
    (u : SpaceModel→Spin)
    (ann : ∀ w,ActualNativeSpinTest Ω w→
      (∫ y,actualHorizontalChartDensity h y*hRe (u y) (actualNativeCovariantDirac h w y))=0)
    (q : CubePoint→Spin) (hq : ActualSpinChartTest (actualCubeImageOpen U Uo) q) :
    (∫ y,actualPhysicalCubeSpinDensity g y*hRe (u (actualSpaceCubeCL.symm y))
      (writtenSpinDirac (actualFrameDiracMatrix (actualPhysicalCubeSpinRows g))
        (actualPhysicalCubeSpinLower g) q y) ∂cubeLebesgue)=0 := by
  let L := actualSpaceCubeCL
  let w : SpaceModel→Spin := fun x=>q (L x)
  have wTestU : ActualNativeSpinTest U w := by
    intro a
    obtain ⟨s,k,sub⟩ := actual_spin_cube_reference_test_pulls_native (actualCubeImageOpen U Uo) q hq a
    refine ⟨s,k,fun x hx=>?_⟩
    have e := sub hx
    change L.symm (L x)∈U at e
    rwa [L.symm_apply_apply] at e
  have wTest : ActualNativeSpinTest Ω w :=
    fun a=>⟨(wTestU a).1,(wTestU a).2.1,(wTestU a).2.2.trans UΩ⟩
  let f := fun y=>actualPhysicalCubeSpinDensity g y*hRe (u (L.symm y))
    (writtenSpinDirac (actualFrameDiracMatrix (actualPhysicalCubeSpinRows g)) (actualPhysicalCubeSpinLower g) q y)
  have W : (fun y=>w (L.symm y))=q := by
    funext y
    change q (L (L.symm y))=q y
    rw [L.apply_symm_apply]
  have E (x : SpaceModel) : f (L x)=
      actualHorizontalChartDensity h x*hRe (u x) (actualNativeCovariantDirac h w x) := by
    have d (a : Fin 2) : DifferentiableAt ℝ (fun y=>w y a) x :=
      (wTestU a).1.differentiable (by simp) x
    have P := actual_native_Dirac_same_regularization_operator g w x d
    rw [W] at P
    unfold f actualPhysicalCubeSpinDensity
    rw [L.symm_apply_apply,P]
    exact (actual_native_weighted_pair_metric_germ U Uo same u w (fun a=>(wTestU a).2.2) x).symm
  change (∫ y,f y ∂cubeLebesgue)=0
  rw [←actual_spaceCubeEquiv_preserves_volume.integral_comp' f]
  exact (integral_congr_ae (ae_of_all volume (fun x=>
    (congrArg f (actual_spaceCubeEquiv_sameCL x)).trans (E x)))).trans (ann w wTest)

#print axioms actual_native_spin_ann_equation_transfers_cube
end
end EMClassification.Tod3.SpinClifford
