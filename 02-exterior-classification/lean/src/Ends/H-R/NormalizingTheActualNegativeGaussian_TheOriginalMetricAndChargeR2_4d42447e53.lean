import C30RSeatEndsOneCountedDegenerateEinsteinMaxwellHorizonHasASingleActualBalanceConstantOnItsOwnConnectedAngularComponentWithItsOriginalElectromagneticChargeAndMaterialDriftR2
open Set Function Filter Matrix MeasureTheory
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

private theorem scale {O:Set E}(A:ActualSmoothNHWrittenData O)(g:Y→ℝ)(k:ℝ)(y:Y):
 let f:=fun z=>k*g z
 chargedNativePhysicalDriftOneForm A f y=k • chargedNativePhysicalDriftOneForm A g y ∧
 chargedNativePhysicalDriftVector A f y=k • chargedNativePhysicalDriftVector A g y ∧
 chargedNativePhysicalDriftNorm A f y=k^2*chargedNativePhysicalDriftNorm A g y:=by
 intro f
 let L:=chargedGaussianAngleInjection
 let η:=chargedNativePhysicalDriftOneForm A g y
 have df:fderiv ℝ f y=k • fderiv ℝ g y:=by
   change fderiv ℝ (k • g) y=k • fderiv ℝ g y
   rw [fderiv_const_smul_field];rfl
 have row:chargedNativePhysicalDriftOneForm A f y=k • η:=by
   change fderiv ℝ f y+(k*g y) • chargedPhysicalDrift A (L y)=k • (fderiv ℝ g y+g y • chargedPhysicalDrift A (L y))
   rw [df,smul_add,mul_smul]
 have vec:chargedNativePhysicalDriftVector A f y=k • chargedNativePhysicalDriftVector A g y:=by
   change chargedPhysicalPlaneSharp A (L y) (chargedNativePhysicalDriftOneForm A f y)=k • chargedPhysicalPlaneSharp A (L y) η
   rw [row];ext <;>simp only [chargedPhysicalPlaneSharp,ContinuousLinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
 refine ⟨row,vec,?_⟩
 change chargedNativePhysicalDriftOneForm A f y (chargedNativePhysicalDriftVector A f y)=k^2*η (chargedNativePhysicalDriftVector A g y)
 rw [row,vec];simp only [ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul];ring

/-- The intrinsic normalization selected by the actual Einstein--Maxwell
balance fixes all native cells at once and keeps the same physical readers. -/
theorem the_actual_same_density_and_its_own_charged_horizon_drift_are_jointly_rescaled_by_the_inverse_negative_balance_to_give_exactly_minus_one_on_every_original_room
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (g:C→ℝ)(gs:ContMDiff PC RModel ∞ g)(gp:∀z,0<g z)(pde:ActualOriginalScreenSolenoidalDensity A g)
 (a₀:ℝ)(neg:a₀<0)
 (bal:∀i y,y∈Metric.ball (chartAt Y i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (g ∘ (chartAt Y i).symm) y=a₀):
 let k:=(-a₀)⁻¹
 let Γ:=fun y=>k*g y
 0<k ∧ ContMDiff PC RModel ∞ Γ ∧ (∀y,0<Γ y) ∧ ActualOriginalScreenSolenoidalDensity A Γ ∧
 ∀i y,y∈Metric.ball (chartAt Y i i) (A i).d→
  actualNativeHorizonWrittenBalance (A i).A (Γ ∘ (chartAt Y i).symm) y= -1 ∧
  chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) y=
   k • chargedNativePhysicalDriftVector (A i).A (g ∘ (chartAt Y i).symm) y:=by
 intro k Γ
 have kp:0<k:=inv_pos.mpr (neg_pos.mpr neg)
 have mp: k*a₀= -1:=by dsimp only [k];field_simp [neg.ne]
 let c:=fun i:C=>chartAt Y i
 let f:=fun i:C=>g ∘ (c i).symm
 let F:=fun i:C=>Γ ∘ (c i).symm
 have one(i:C)(y:Y):chargedNativePhysicalDriftVector (A i).A (F i) y=k • chargedNativePhysicalDriftVector (A i).A (f i) y:=(scale (A i).A (f i) k y).2.1
 refine ⟨kp,contMDiff_const.mul gs,fun y=>mul_pos kp (gp y),?_,?_⟩
 · intro i y hy
   let a:=fun l=>trueNativeGenuineHorizonAngularMassFlux (A i).A (f i) l
   let b:=fun l=>trueNativeGenuineHorizonAngularMassFlux (A i).A (F i) l
   have mass(l:Fin 2):b l=k • a l:=by
     funext z
     change _*(![_,_]:Fin 2→ℝ) l=k*(_*(![_,_]:Fin 2→ℝ) l)
     rw [one]
     fin_cases l <;> simp [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
   have prev:=pde i y hy
   change (∑l:Fin 2,fderiv ℝ (a l) y (trueChargedAngularBasis l))=0 at prev
   change (∑l:Fin 2,fderiv ℝ (b l) y (trueChargedAngularBasis l))=0
   simp only [mass,fderiv_const_smul_field,Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.mul_sum,prev,mul_zero]
 · intro i y hy
   refine ⟨?_,one i y⟩
   have nn:= (scale (A i).A (f i) k y).2.2
   change chargedNativePhysicalDriftNorm (A i).A (F i) y=k^2*chargedNativePhysicalDriftNorm (A i).A (f i) y at nn
   have prev:=bal i y hy
   let h:=(A i).A;let z:=chargedGaussianAngleInjection y
   change f i y*h.ellV z-chargedNativePhysicalDriftNorm h (f i) y/f i y=a₀ at prev
   change (k*f i y)*h.ellV z-chargedNativePhysicalDriftNorm h (F i) y/(k*f i y)= -1
   rw [nn,←mp,←prev]
   field_simp [kp.ne',(gp _).ne'];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_same_density_and_its_own_charged_horizon_drift_are_jointly_rescaled_by_the_inverse_negative_balance_to_give_exactly_minus_one_on_every_original_room
