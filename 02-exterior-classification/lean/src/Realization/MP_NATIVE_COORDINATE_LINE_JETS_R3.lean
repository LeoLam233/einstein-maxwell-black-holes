import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_JET_REGULARITY
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_MODEL_SLOTS_R3
import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7

/-! Identify every proved finite-Coulomb line jet with the
actual native coordinate derivative in the original MP
Cartesian spacetime product. The time derivative is zero. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4630
set_option maxHeartbeats 3400000
local notation "X" => SpaceTimeModel

def normMPNativeSpatialProjection : X→L[ℝ]Spatial :=
  ContinuousLinearMap.pi (fun i:Fin 3=>axisRead i.succ)

theorem norm_MP_native_spatial_projection_axes
    (i:Fin 3) :
      normMPNativeSpatialProjection (eAxis (0:Ix4))=0 ∧
        normMPNativeSpatialProjection (eAxis i.succ)=mpPhysicalAxis i := by
  constructor
  · funext j
    change (eAxis 0) j.succ=0
    simp [eAxis,Fin.succ_ne_zero]
  · funext j
    change (eAxis i.succ) j.succ=(Pi.single i (1:ℝ) : Spatial) j
    by_cases h:j=i
    · subst j
      simp [eAxis]
    · simp [eAxis,h]

theorem norm_MP_actual_chart_partial_from_same_native_line
    (g:Spatial→ℝ) (z:X) (d:DifferentiableAt ℝ g (normMPNativeSpatialProjection z))
    (p:Fin 3→ℝ)
    (D:∀i:Fin 3,HasDerivAt (fun t:ℝ=>g (normMPNativeSpatialProjection z+t • mpPhysicalAxis i)) (p i) 0)
    (j:Ix4) :
    chartPartial (g ∘ normMPNativeSpatialProjection) z j=Fin.cases 0 p j := by
  let L := normMPNativeSpatialProjection
  have H := (d.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have Q (w:X) : fderiv ℝ (g ∘ L) z w=fderiv ℝ g (L z) (L w) :=
    congrArg (fun T:X→L[ℝ]ℝ=>T w) H
  refine Fin.cases ?_ (fun i=>?_) j
  · change fderiv ℝ (g ∘ L) z (eAxis 0)=0
    rw [Q,(norm_MP_native_spatial_projection_axes 0).1,map_zero]
  · change fderiv ℝ (g ∘ L) z (eAxis i.succ)=p i
    rw [Q,(norm_MP_native_spatial_projection_axes i).2]
    let A : ℝ→L[ℝ]Spatial := ContinuousLinearMap.toSpanSingleton ℝ (mpPhysicalAxis i)
    let F := fun t:ℝ=>L z+t • mpPhysicalAxis i
    have dF : HasDerivAt F (mpPhysicalAxis i) 0 := by
      have T := (A.hasFDerivAt (x:=(0:ℝ))).const_add (L z)
      simpa [F,A] using T.hasDerivAt
    have J : HasDerivAt (g ∘ F) (fderiv ℝ g (L z) (mpPhysicalAxis i)) 0 := by
      have e : F 0=L z := by simp [F]
      have dg : HasFDerivAt g (fderiv ℝ g (L z)) (F 0) := e.symm ▸ d.hasFDerivAt
      exact dg.comp_hasDerivAt 0 dF
    exact J.unique (D i)

namespace MPCenters
variable {k:ℕ}

theorem actualMP_native_all_cartesian_scalar_and_log_words
    (P:MPCenters k) (z:X) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val) (i j:Ix4) :
    chartPartial (P.actualMPAmbientH ∘ normMPNativeSpatialProjection) z i=
      Fin.cases 0 (P.actualMPAmbientAxisGradient x.val) i ∧
    chartPartial ((fun y=>Real.log (P.actualMPAmbientH y)) ∘ normMPNativeSpatialProjection) z i=
      Fin.cases 0 (P.actualMPAmbientLogGradient x.val) i ∧
    (∀m:Fin 3,chartPartial ((fun y=>P.actualMPAmbientLogGradient y m) ∘ normMPNativeSpatialProjection) z j=
      Fin.cases 0 (fun n=>P.actualMPAmbientLogHessian x.val n m) j) := by
  obtain ⟨H,_⟩ := P.actualMP_native_exterior_smooth_field_and_axis_gradient x
  obtain ⟨L,g⟩ := P.actualMP_native_exterior_log_first_grad_smooth x
  obtain ⟨L₁,L₂,_,_⟩ := P.actualMP_true_log_first_second_and_harmonic x
  refine ⟨norm_MP_actual_chart_partial_from_same_native_line _ z
    (Z.symm ▸ H.differentiableAt (by simp)) _ (fun i=>Z.symm ▸ P.actualMPAmbientAxisGradient_reads_true_first x i) i,
    norm_MP_actual_chart_partial_from_same_native_line _ z
    (Z.symm ▸ L.differentiableAt (by simp)) _ (fun i=>Z.symm ▸ L₁ i) i,?_⟩
  intro m
  exact norm_MP_actual_chart_partial_from_same_native_line _ z
    (Z.symm ▸ (g m).differentiableAt (by simp)) _ (fun n=>Z.symm ▸ L₂ n m) j

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_native_spatial_projection_axes
#print axioms EMClassification.norm_MP_actual_chart_partial_from_same_native_line
#print axioms EMClassification.MPCenters.actualMP_native_all_cartesian_scalar_and_log_words
