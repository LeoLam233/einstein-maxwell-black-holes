import TOD4_HORIZONTAL_ZERO_CURVATURE_PRIMITIVE_R4
import TOD4_HORIZONTAL_HODGE_DENSITY_FRAME_R4
import integration_tod3.SpinActualNativeParallelAllDirections

/-! Exact C30R (curvature)→(primitive) on the same actual
stationary product. Vanishing of c from the original Dirac book
determines Ω and the entire spatial exterior derivative of the
one global prescribed w_sp. The time normalizations therefore
produce the same full Θ, without independently killing periods. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11200000

theorem actual_spatial_bilinear_acknowledges_all_axes
    (A B : SpaceModel→L[ℝ] SpaceModel→L[ℝ]ℝ)
    (e : ∀ i j,A (endUnitAxis i) (endUnitAxis j)=B (endUnitAxis i) (endUnitAxis j)) :
    A=B := by
  have R (i : Ix3) : A (endUnitAxis i)=B (endUnitAxis i) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [←sum_smul_endUnitAxis v,map_sum,map_sum]
    simp only [map_smul,e]
  apply ContinuousLinearMap.ext
  intro u
  rw [←sum_smul_endUnitAxis u,map_sum,map_sum]
  simp only [map_smul,R]

theorem actual_horizontal_true_curvature_matrix_zero_from_same_c
    (ρ : ℝ) (ρ₀ : ρ≠0) (Ω : M3) (sk : ∀ i j,Ω i j= -Ω j i)
    (c : V3) (read : c=horizontalCurvatureDensityRead ρ Ω) (zero : c=0) :
    Ω=0 := by
  have K := horizontalCurvature_density_read_inverse ρ ρ₀ Ω sk
  rw [←read,zero] at K
  rw [←K]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [horizontalCurvatureMatrix]

theorem actual_same_horizontal_zero_c_produces_normalized_original_Theta_primitive
    (D : HorizontalProduct→ℝ) (Wsp : SpaceModel→SpaceModel→L[ℝ]ℝ)
    (x : HorizontalProduct) (Θ : TwoCLM HorizontalProduct)
    (hD : DifferentiableAt ℝ D x) (hW : DifferentiableAt ℝ Wsp x.2)
    (hT : Θ horizontalUnitTime=fderiv ℝ D x)
    (hSk : ∀ U V,Θ U V= -Θ V U)
    (a ρ : ℝ) (ρ₀ : ρ≠0) (Ω : M3) (sk : ∀ i j,Ω i j= -Ω j i)
    (c : V3) (read : c=horizontalCurvatureDensityRead ρ Ω) (zero : c=0)
    (originalCurvature : ∀ i j,
      a*Ω i j=
        fderiv ℝ Wsp x.2 (endUnitAxis i) (endUnitAxis j)-
        fderiv ℝ Wsp x.2 (endUnitAxis j) (endUnitAxis i)-
        Θ (productSpatialInsert (endUnitAxis i)) (productSpatialInsert (endUnitAxis j))) :
    horizontalExplicitPrimitive D Wsp x horizontalUnitTime=1-D x ∧
      (∀ U V,fderiv ℝ (horizontalExplicitPrimitive D Wsp) x U V-
        fderiv ℝ (horizontalExplicitPrimitive D Wsp) x V U=Θ U V) ∧
      fderiv ℝ (horizontalExplicitPrimitive D Wsp) x horizontalUnitTime=0 := by
  have Ω0 := actual_horizontal_true_curvature_matrix_zero_from_same_c ρ ρ₀ Ω sk c read zero
  let J := ContinuousLinearMap.inr ℝ ℝ SpaceModel
  let Θsp : SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ :=
    ((ContinuousLinearMap.compL ℝ SpaceModel HorizontalProduct ℝ).flip J).comp (Θ.comp J)
  let d := fderiv ℝ Wsp x.2
  let dW : SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ := d-d.flip
  have sameAxes (i j : Ix3) : dW (endUnitAxis i) (endUnitAxis j)=Θsp (endUnitAxis i) (endUnitAxis j) := by
    have R := originalCurvature i j
    rw [Ω0] at R
    change a*(0:ℝ)=dW (endUnitAxis i) (endUnitAxis j)-Θsp (endUnitAxis i) (endUnitAxis j) at R
    linarith only [R]
  have E := actual_spatial_bilinear_acknowledges_all_axes dW Θsp sameAxes
  have same (u v : SpaceModel) :
      fderiv ℝ Wsp x.2 u v-fderiv ℝ Wsp x.2 v u=
        Θ (productSpatialInsert u) (productSpatialInsert v) :=
    congrArg (fun B : SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ=>B u v) E
  exact actualPrimitive_after_zeroHorizontalCurvature D Wsp x Θ hD hW hT hSk same

#print axioms actual_spatial_bilinear_acknowledges_all_axes
#print axioms actual_horizontal_true_curvature_matrix_zero_from_same_c
#print axioms actual_same_horizontal_zero_c_produces_normalized_original_Theta_primitive
end
end EMClassification.Tod3.Recovery