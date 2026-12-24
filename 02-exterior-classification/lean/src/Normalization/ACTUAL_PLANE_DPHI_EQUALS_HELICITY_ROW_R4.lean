import TOD2_NORM_ACTUAL_HELICITY_PULLS_BACK_TO_GRAPH_ROW_R3
import TOD2_NORM_ACTUAL_NORMALIZED_PLANE_MAXWELL_GREEN_R11

/-! The physical native Maxwell row in the normal-frame
helicity is the same planar derivative dΦ as in Stokes.
No choice of an off-plane potential is involved. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Matrix BigOperators ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4850
set_option maxHeartbeats 4700000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V4" => SpaceTimeModel
local notation "X" => NormPlane

theorem norm_actual_native_electric_spatial_row
    (F:Cov2) (z:V4) (u:E) :
    chartB F z (eAxis 0) (normOriginalTailFrame (0,u))=
      ∑i:Ix3,u i*F z 0 i.succ := by
  have axis (i:Ix3) : normOriginalTailFrame (0,endUnitAxis i)=eAxis i.succ := by
    apply normOriginalTailFrame.symm.injective
    exact (normOriginalTailFrame.symm_apply_apply _).trans (norm_cartesianWrittenTail_actual_spatial_axis i).symm
  have u₀ : u=∑i:Ix3,u i • endUnitAxis i := by
    ext j
    change u j=(∑i:Ix3,u i • endUnitAxis i) j
    simp [endUnitAxis,eq_comm]
  let L : E→L[ℝ]V4 := normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  change chartB F z (eAxis 0) (L u)=_
  conv_lhs => rw [u₀]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  change u i*chartB F z (eAxis 0) (normOriginalTailFrame (0,endUnitAxis i))=_
  rw [axis,chartB_axes]

theorem norm_actual_native_complex_row_as_physical_contractions
    (F B:Cov2) (z:V4) (u:E) :
    normActualPhysicalMaxwellComplexCovector (F z) (B z) u=
      (chartB F z (eAxis 0) (normOriginalTailFrame (0,u)):ℂ)+
        Complex.I*(chartB B z (eAxis 0) (normOriginalTailFrame (0,u)):ℂ) := by
  have axes : WithLp.toLp 2 (fun i:Ix3=>u i)=u := by ext i;rfl
  have K := norm_actual_physical_complex_covector_axis_slots (F z) (B z) (fun i:Ix3=>u i)
  rw [axes] at K
  rw [K,norm_actual_native_electric_spatial_row,norm_actual_native_electric_spatial_row]
  unfold complexPhysicalPair
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  push_cast
  ring

theorem norm_actual_real_planar_dPhi_is_same_offplane_field_row
    (F B:Cov2) (Z:ℝ) (v:NormPlane→ℝ) (x:X) (φ:X→ℂ) (z0:0<Z)
    (vr:ContDiffAt ℝ 2 v x)
    (actual:let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
      ∀u:X,fderiv ℝ φ x u=
        (chartB F (P x) (eAxis 0) (fderiv ℝ P x u):ℂ)+
          Complex.I*(chartB B (P x) (eAxis 0) (fderiv ℝ P x u):ℂ))
    (u:X) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let z := normOriginalTailFrame (0,P (0,x))
    let d := normActualPhysicalMaxwellComplexCovector (F z) (B z)
    fderiv ℝ φ x u=d (fderiv ℝ P (0,x) (0,u)) := by
  intro P z d
  let J := fun y:X=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,y)
  let L : E→L[ℝ]V4 := normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have eq : J=L ∘ P ∘ I := by
    funext y
    have T := norm_actual_physical_unscaled_same_collar Z z0 v ((0,y):U)
    have S : normNormalizedFromPhysicalTransverse Z ((0,y):U)=(0,y) := by
      simp [normNormalizedFromPhysicalTransverse]
    rw [S] at T
    change normOriginalTailFrame (0,normPhysicalTransverseCollarPoint Z v (0,y))=
      normOriginalTailFrame (0,P (0,y))
    rw [T]
  have jx : J x=z := congrFun eq x
  have pR : DifferentiableAt ℝ P (0,x) :=
    (norm_actual_physical_collar_map_is_C2 Z v (0,x) vr).differentiableAt (by decide)
  have dd : fderiv ℝ J x u=L (fderiv ℝ P (0,x) (0,u)) := by
    have Fd := ((L.hasFDerivAt.comp (0,x) pR.hasFDerivAt).comp x I.hasFDerivAt).fderiv
    change fderiv ℝ (L ∘ P ∘ I) x=_ at Fd
    rw [eq,Fd]
    rfl
  have A := actual u
  change fderiv ℝ φ x u=(chartB F (J x) (eAxis 0) (fderiv ℝ J x u):ℂ)+
    Complex.I*(chartB B (J x) (eAxis 0) (fderiv ℝ J x u):ℂ) at A
  rw [A,jx,dd]
  change _=normActualPhysicalMaxwellComplexCovector (F z) (B z) _
  rw [norm_actual_native_complex_row_as_physical_contractions]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_native_electric_spatial_row
#print axioms EMClassification.norm_actual_native_complex_row_as_physical_contractions
#print axioms EMClassification.norm_actual_real_planar_dPhi_is_same_offplane_field_row
