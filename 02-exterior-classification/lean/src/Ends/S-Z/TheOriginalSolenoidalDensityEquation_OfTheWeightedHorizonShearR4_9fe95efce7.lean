import C30RSeatEndsTheSameGenuineChargedGaussianAndOneScalarOnItsCountedAngularBodyProduceTheActualInvariantDriftAndItsNormInEveryOverlappingNativeRoomR2
import C30RSeatEndsOneActualDegenerateGaussianAtlasRetainsTheLiteralEightPhysicalScreenReadersAsAngularFunctionsBeforeTakingTheTrueChargedCurrent
import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.StationaryRicci Tod3.RestHarmonic Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)

def trueNativeGenuineHorizonAngularMassFlux {U:Set E}(A:ActualSmoothNHWrittenData U)(g:Y→ℝ)(i:Fin 2)(y:Y):ℝ:=
 let v:Y:=chargedNativePhysicalDriftVector A g y
 actualNHScreenDensity A.a A.b A.c (chargedGaussianAngleInjection y)*(![v.1,v.2]:Fin 2→ℝ) i

/-- A positive density solving the two-dimensional physical divergence equation
does not have to solve an auxiliary equation in the artificial normal directions. -/
theorem the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon
 {U:Set E}{O:Set Y}(A:ActualSmoothNHWrittenData U)(uo:IsOpen U)(oo:IsOpen O)
 (proj:MapsTo chargedGaussianAngleProjection U O)(axis:MapsTo chargedGaussianAngleInjection O U)
 (sole:originalHorizonDataDependOnTheSameActualAngularPlane A)(g:Y→ℝ)(gs:ContDiffOn ℝ ∞ g O)
 (zero:∀y∈O,(∑i:Fin 2,fderiv ℝ (trueNativeGenuineHorizonAngularMassFlux A g i) y (trueChargedAngularBasis i))=0):
 let Γ:=g ∘ chargedGaussianAngleProjection
 let D:=originalNHNativeAngularDerivative
 let W:=fun (i:Fin 2)(z:E)=>D i Γ z+Γ z*actualNHScreenOneForm A.h₁ A.h₂ i z
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 ContDiffOn ℝ ∞ Γ U ∧ ∀x∈U,(∑i:Fin 2,∑j:Fin 2,h i j x*S i j x)=0:=by
 intro Γ D W h S
 let P:=chargedGaussianAngleProjection
 let L:=chargedGaussianAngleInjection
 let v:=originalNHNativeRaised A W
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let m:=trueNativeGenuineHorizonAngularMassFlux A g
 let a:=trueChargedAngularBasis
 have back(y:Y):P (L y)=y:=by ext <;> simp [P,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have basis(i:Fin 2):P (eAxis (actualNHScreenIx i))=a i:=by
   fin_cases i <;> ext <;> simp [P,a,trueChargedAngularBasis,actualNHScreenIx,chargedGaussianAngleProjection,axisRead,eAxis]
 have gr:ContDiffOn ℝ ∞ Γ U:=gs.comp P.contDiff.contDiffOn proj
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) U:=(actual_chartPartial_smoothCoefficients Γ U uo gr (actualNHScreenIx i)).add (gr.mul (A.screen_h_smooth i))
 have dv(i:Fin 2):ContDiffOn ℝ ∞ (v i) U:=by
   change ContDiffOn ℝ ∞ (fun z=>∑j:Fin 2,h i j z*W j z) U
   simp only [Fin.sum_univ_two]
   exact ((A.screen_inverse_entries_smooth i 0).mul (ws 0)).add ((A.screen_inverse_entries_smooth i 1).mul (ws 1))
 have deriv(i:Fin 2){x:E}(hx:x∈U):D i Γ x=fderiv ℝ g (P x) (a i):=by
   have df:=((gs.contDiffAt (oo.mem_nhds (proj hx))).differentiableAt (by simp)).hasFDerivAt
   change fderiv ℝ (g∘P) x (eAxis (actualNHScreenIx i))=_
   rw [(df.comp x P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,basis]
 have mass(i:Fin 2){x:E}(hx:x∈U):ρ x*v i x=m i (P x):=by
   let y:=P x;let z:=L y
   have hy:y∈O:=proj hx
   have rz:z∈U:=axis hy
   obtain ⟨_,h₀,h₁,z₀,z₁,z₂,_,_⟩:=sole x
   change A.h₁ x=A.h₁ z at h₀;change A.h₂ x=A.h₂ z at h₁
   change A.a x=A.a z at z₀;change A.b x=A.b z at z₁;change A.c x=A.c z at z₂
   let angleForm:Y→L[ℝ]ℝ:=chargedNativePhysicalDriftOneForm A g y
   have wrow(k:Fin 2):angleForm (a k)=W k x:=by
     change fderiv ℝ g y (a k)+g y*chargedPhysicalDrift A z (a k)=D k Γ x+g (P x)*actualNHScreenOneForm A.h₁ A.h₂ k x
     rw [deriv k hx];fin_cases k <;> simp [a,trueChargedAngularBasis,chargedPhysicalDrift,chargedPhysicalPlaneForm,actualNHScreenOneForm,y,h₀,h₁]
   let w:=fun (k:Fin 2)(_t:E)=>W k x
   have sharp:chargedNativePhysicalDriftVector A g y=(originalNHNativeRaised A w 0 z,originalNHNativeRaised A w 1 z):=
     (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A y angleForm w (fun k=>wrow k)).1
   have rho:ρ x=ρ z:=by change Real.sqrt (gncScreenDet (A.a x) (A.b x) (A.c x))=Real.sqrt (gncScreenDet (A.a z) (A.b z) (A.c z));rw [z₀,z₁,z₂]
   have vr(k:Fin 2):v k x=originalNHNativeRaised A w k z:=by
     change (∑j:Fin 2,actualNHScreenInverse A.a A.b A.c x k j*W j x)=(∑j:Fin 2,actualNHScreenInverse A.a A.b A.c z k j*W j x)
     simp only [actualNHScreenInverse,z₀,z₁,z₂]
   change ρ x*v i x=ρ z*(![(chargedNativePhysicalDriftVector A g y).1,(chargedNativePhysicalDriftVector A g y).2]:Fin 2→ℝ) i
   rw [rho,vr,sharp];fin_cases i <;> rfl
 refine ⟨gr,?_⟩
 intro x hx
 have mstr(i:Fin 2):ContDiffAt ℝ ∞ (m i) (P x):=by
   let z:=L (P x)
   have hz:z∈U:=axis (proj hx)
   have reg:ContDiffAt ℝ ∞ (fun w:E=>ρ w*v i w) z:=(A.screen_volume_smooth.mul (dv i)).contDiffAt (uo.mem_nhds hz)
   have loc:m i=ᶠ[𝓝 (P x)] ((fun w:E=>ρ w*v i w) ∘ L):=by
     filter_upwards [oo.mem_nhds (proj hx)] with u hu
     have r:=mass i (axis hu);rw [back] at r;exact r.symm
   exact (reg.comp (P x) L.contDiff.contDiffAt).congr_of_eventuallyEq loc
 have ds(i:Fin 2):D i (fun w:E=>ρ w*v i w) x=fderiv ℝ (m i) (P x) (a i):=by
   have eq:(fun w:E=>ρ w*v i w)=ᶠ[𝓝 x](m i ∘ P):=by
     filter_upwards [uo.mem_nhds hx] with w hw using mass i hw
   change fderiv ℝ (fun w:E=>ρ w*v i w) x (eAxis (actualNHScreenIx i))=_
   rw [eq.fderiv_eq,(((mstr i).differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,basis]
 let d:=originalNHNativeCovectorDerivative A W
 have native:= (the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A uo x hx W (fun i=>((ws i).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp))).2.2
 change (∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*d i j x) at native
 simp only [ds] at native
 have tr:(∑i:Fin 2,∑j:Fin 2,h i j x*d i j x)=0:=(mul_eq_zero.mp (native.symm.trans (zero _ (proj hx)))).resolve_left (Real.sqrt_pos.mpr (A.positive x hx)).ne'
 change (∑i:Fin 2,∑j:Fin 2,h i j x*((d i j x+d j i x)/2))=0
 simp only [Fin.sum_univ_two,show h 1 0 x=h 0 1 x from rfl] at tr ⊢;linarith only [tr]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon
