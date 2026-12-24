import integration_tod3.SpinActualNativeOrthoSpinCurvature
import integration_tod3.SpinActualRealPairCurvatureEnergy

/-! Actual real Lichnerowicz in every legitimate spatial chart.
The scalar is fully contracted with the actual inverse metric;
there is no same-chart h=I or first-jet normalization premise. -/
namespace EMClassification.Tod3.SpinClifford
open scoped ContDiff BigOperators
noncomputable section

theorem actual_native_Dirac_frame_first_contraction
    (F : SpinRealMatrix) (U : Ix3→Spin) :
    (∑ i : Ix3,clV (fun a=>F i a) (U i))=
      diracJet (fun a=>∑ i : Ix3,F i a • U i) := by
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [diracJet,Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero] <;>
    spin_components

set_option maxHeartbeats 2000000 in
theorem actual_native_Dirac_frame_second_contraction
    (F : SpinRealMatrix) (N : SecondSpinJet) :
    (∑ i : Ix3,∑ j : Ix3,clV (fun a=>F i a) (clV (fun a=>F j a) (N i j)))=
      diracSquaredAt (fun a b=>∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • N i j) := by
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [diracSquaredAt,diracJet,Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero] <;>
    spin_components

theorem actual_native_Dirac_reads_actual_orthonormal_first_jet
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) :
    actualNativeCovariantDirac h z x=diracJet (actualNativeOrthoSpinFirst h z x) :=
  actual_native_Dirac_frame_first_contraction (actualSpinFrame (h x))
    (fun i=>actualNativeSpinCov h i z x)

theorem actual_native_arbitrary_chart_Lichnerowicz_real_pair
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (x : SpaceModel) :
    hRe (actualNativeCovariantDirac h (actualNativeCovariantDirac h z) x) (z x)=
      hRe (roughAt (actualNativeOrthoSpinSecond h z x)) (z x)+
        actualNativeFullScalarCurvature h x/4*sqSpin (z x) := by
  let F := actualSpinFrame (h x)
  let N := actualNativeOrthoSpinSecond h z x
  let R := actualNativeFullPlaneCurvature h x
  have D := actual_native_Dirac_square_tensor_Hessian h H sy po z Z x
  have d : actualNativeCovariantDirac h (actualNativeCovariantDirac h z) x=diracSquaredAt N :=
    D.trans (actual_native_Dirac_frame_second_contraction F (actualNativeSpinTensorHessian h z x))
  have C (p : Ix3) :
      N (actualSpinPlane p).1 (actualSpinPlane p).2-
        N (actualSpinPlane p).2 (actualSpinPlane p).1=writtenSpinConnection (R p) (z x) := by
    have E := actual_native_ortho_spin_Hessian_commutator h H sy po z Z x
      (actualSpinPlane p).1 (actualSpinPlane p).2
    have eq : actualSpinSkewCoefficients (actualNativeFramePlaneCurvatureMatrix h x
        (actualSpinPlane p).1 (actualSpinPlane p).2)=R p := by
      funext a
      fin_cases a <;> rfl
    rwa [eq] at E
  rw [d,actual_spin_real_pair_Lichnerowicz (z x) N R (C 0) (C 1) (C 2),
    actual_native_arbitrary_chart_scalar_plane_trace h H sy po x]
  change hRe (roughAt N) (z x)-(R 0 0+R 1 1+R 2 2)/2*sqSpin (z x)=
    hRe (roughAt N) (z x)+(-2*(R 0 0+R 1 1+R 2 2))/4*sqSpin (z x)
  ring

#print axioms actual_native_Dirac_frame_second_contraction
#print axioms actual_native_Dirac_reads_actual_orthonormal_first_jet
#print axioms actual_native_arbitrary_chart_Lichnerowicz_real_pair
end
end EMClassification.Tod3.SpinClifford
