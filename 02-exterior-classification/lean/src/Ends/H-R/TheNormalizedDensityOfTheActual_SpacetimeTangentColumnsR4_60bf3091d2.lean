import C30RSeatEndsOneActualDegenerateGaussianAtlasRetainsTheLiteralEightPhysicalScreenReadersAsAngularFunctionsBeforeTakingTheTrueChargedCurrent
import C30RSeatEndsTheGaussianQuadraticTimeCoefficientAndTheDriftNormOfOneGenuineDegenerateHorizonDefineOneSmoothCandidateBalanceConstantOnItsOwnEntireOriginalAngularLabel
import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3
open Set Function Filter
open scoped ContDiff Topology Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase Y

def originalChargedAngularGram {U:Set E}(A:ActualSmoothNHWrittenData U)(z:E):Y→L[ℝ]Y→L[ℝ]ℝ:=
 (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (chargedPhysicalPlaneForm (A.a z) (A.b z))+
 (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (chargedPhysicalPlaneForm (A.b z) (A.c z))

theorem originalChargedAngularGram_apply {U:Set E}(A:ActualSmoothNHWrittenData U)(z:E)(u v:Y):
 originalChargedAngularGram A z u v=chargedTrueScreenG A z u v:=by
 change u.1*(A.a z*v.1+A.b z*v.2)+u.2*(A.b z*v.1+A.c z*v.2)=_
 unfold chargedTrueScreenG;ring

def originalChargedNativePhaseVector(p:P):E:=p.1 • eAxis 0+p.2.1 • eAxis 1+chargedGaussianAngleInjection p.2.2
def originalChargedNativeGammaRadius(g:Y→ℝ)(p:P):P:=(p.1,g p.2.2*p.2.1,p.2.2)

theorem the_physical_frechet_derivative_of_the_same_density_radius_replacement_has_its_actual_angular_shear
 (g:Y→ℝ)(p:P)(dg:DifferentiableAt ℝ g p.2.2)(w:P):
 fderiv ℝ (originalChargedNativeGammaRadius g) p w=(w.1,g p.2.2*w.2.1+p.2.1*fderiv ℝ g p.2.2 w.2.2,w.2.2):=by
 let T:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
 let S:=ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)
 let R:=(ContinuousLinearMap.fst ℝ ℝ Y).comp S
 let Q:=(ContinuousLinearMap.snd ℝ ℝ Y).comp S
 have dG:HasFDerivAt (g ∘ Q) ((fderiv ℝ g p.2.2).comp Q) p:=dg.hasFDerivAt.comp p Q.hasFDerivAt
 have d:HasFDerivAt (originalChargedNativeGammaRadius g)
  (T.prod (((g p.2.2) • R+(R p) • (fderiv ℝ g p.2.2).comp Q).prod Q)) p:=by
   exact T.hasFDerivAt.prodMk ((dG.mul R.hasFDerivAt).prodMk Q.hasFDerivAt)
 rw [d.fderiv];rfl

private theorem originalPhaseMetric {U:Set E}(A:ActualSmoothNHWrittenData U)(coeff:originalHorizonDataDependOnTheSameActualAngularPlane A)(p u v:P):
 let z:=originalChargedNativePhaseVector p
 let y:=chargedGaussianAngleInjection p.2.2
 chartB A.metric z (originalChargedNativePhaseVector u) (originalChargedNativePhaseVector v)=
 actualNHOriginalGaussianGauge (originalChargedAngularGram A y) (chargedPhysicalDrift A y) (A.ellV y) p.2.1 u v:=by
 intro z y
 have yz:chargedGaussianAngleProjection z=p.2.2:=by ext <;> simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 have rz:axisRead 1 z=p.2.1:=by simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 obtain ⟨lr,h₁,h₂,gr₁,gr₂,gr₃,_⟩:=coeff z
 rw [yz] at lr h₁ h₂ gr₁ gr₂ gr₃
 have M00:A.metric z 0 0=axisRead 1 z*(axisRead 1 z*A.ellV z):=rfl
 have M01:A.metric z 0 1=1:=rfl
 have M02:A.metric z 0 2=axisRead 1 z*A.h₁ z:=rfl
 have M03:A.metric z 0 3=axisRead 1 z*A.h₂ z:=rfl
 have M10:A.metric z 1 0=1:=rfl
 have M11:A.metric z 1 1=0:=rfl
 have M12:A.metric z 1 2=0:=rfl
 have M13:A.metric z 1 3=0:=rfl
 have M20:A.metric z 2 0=axisRead 1 z*A.h₁ z:=rfl
 have M21:A.metric z 2 1=0:=rfl
 have M22:A.metric z 2 2=A.a z:=rfl
 have M23:A.metric z 2 3=A.b z:=rfl
 have M30:A.metric z 3 0=axisRead 1 z*A.h₂ z:=rfl
 have M31:A.metric z 3 1=0:=rfl
 have M32:A.metric z 3 2=A.b z:=rfl
 have M33:A.metric z 3 3=A.c z:=rfl
 have leg (w:P):originalChargedNativePhaseVector w=w.1 • eAxis 0+w.2.1 • eAxis 1+(w.2.2.1 • eAxis 2+w.2.2.2 • eAxis 3):=rfl
 rw [leg u,leg v]
 simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,chartB_axes,M00,M01,M02,M03,M10,M11,M12,M13,M20,M21,M22,M23,M30,M31,M32,M33,actualNHOriginalGaussianGauge,originalChargedAngularGram_apply,rz,lr,h₁,h₂,gr₁,gr₂,gr₃]
 change _=u.1*v.2.1+v.1*u.2.1+p.2.1^2*A.ellV y*u.1*v.1+p.2.1*u.1*(A.h₁ y*v.2.2.1+A.h₂ y*v.2.2.2)+p.2.1*v.1*(A.h₁ y*u.2.2.1+A.h₂ y*u.2.2.2)+chargedTrueScreenG A y u.2.2 v.2.2
 unfold chargedTrueScreenG
 dsimp only [y]
 ring

/-- This is the actual four-dimensional metric of the Einstein--Maxwell near
horizon limit, evaluated on the Frechet derivative of r=Gamma*x. Neither
the two mixed rows nor the time square are supplied as external data. -/
theorem the_actual_normalized_charged_Gaussian_metric_in_its_own_density_radius_is_the_native_one_drift_model_on_every_pair_of_spacetime_tangent_vectors
 {U:Set E}(A:ActualSmoothNHWrittenData U)(coeff:originalHorizonDataDependOnTheSameActualAngularPlane A)
 (g:Y→ℝ)(p:P)(zs:chargedGaussianAngleInjection p.2.2∈U)(dg:DifferentiableAt ℝ g p.2.2)(gp:0<g p.2.2)
 (norm:actualNativeHorizonWrittenBalance A g p.2.2= -1)(u v:P):
 let z:=chargedGaussianAngleInjection p.2.2
 let f:=originalChargedNativeGammaRadius g
 let d:=fderiv ℝ f p
 chartB A.metric (originalChargedNativePhaseVector (f p)) (originalChargedNativePhaseVector (d u)) (originalChargedNativePhaseVector (d v))=
 actualNHSameOneNormalizedModel (originalChargedAngularGram A z) (g p.2.2) p.2.1 (chargedNativePhysicalDriftVector A g p.2.2) u v:=by
 intro z f d
 let q:=p.2.2;let Γ:=g q;let h:=chargedPhysicalDrift A z;let G:=originalChargedAngularGram A z
 let η:=chargedNativePhysicalDriftOneForm A g q;let W:=chargedNativePhysicalDriftVector A g q
 have wr:W=chargedPhysicalPlaneSharp A z η:=rfl
 have read(t:Y):G W t=η t:=(originalChargedAngularGram_apply A z W t).trans ((the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen A z zs η W).2 wr t)
 have mix(t:Y):G W t=Γ*h t+fderiv ℝ g q t:=by rw [read];change fderiv ℝ g q t+Γ*h t=_;ring
 have sy(u v:Y):G u v=G v u:=by simp only [G,originalChargedAngularGram_apply,chargedTrueScreenG];ring
 have gt:Γ≠0:=gp.ne'
 have n:Γ*A.ellV z-η W/Γ= -1:=norm
 have balance:Γ^2*A.ellV z= -Γ+G W W:=by rw [read];field_simp [gt] at n;linear_combination n
 have out:=actualNH_original_Gaussian_reread_after_true_Gamma_radius G h (fderiv ℝ g q) Γ p.2.1 (A.ellV z) W sy mix balance u v
 rw [originalPhaseMetric A coeff (f p) (d u) (d v)]
 have leg(w:P):d w=(w.1,Γ*w.2.1+p.2.1*fderiv ℝ g q w.2.2,w.2.2):=the_physical_frechet_derivative_of_the_same_density_radius_replacement_has_its_actual_angular_shear g p dg w
 rw [leg u,leg v];exact out
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_frechet_derivative_of_the_same_density_radius_replacement_has_its_actual_angular_shear
#print axioms EMClassification.C30RSeatEnds.the_actual_normalized_charged_Gaussian_metric_in_its_own_density_radius_is_the_native_one_drift_model_on_every_pair_of_spacetime_tangent_vectors
