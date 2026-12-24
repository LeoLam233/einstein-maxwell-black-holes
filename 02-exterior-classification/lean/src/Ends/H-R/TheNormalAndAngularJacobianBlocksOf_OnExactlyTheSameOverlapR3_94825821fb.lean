import C30RSeatEndsTheActualZeroGravityMaterialReferenceOwnsAWholeAtlasOfSmoothChargedScreenModelsFromTheSameGaussianWriterAndOriginalFields
import C30RSeatEndsTheTwoChartsOfTheSameNonmaterialGaussianArmHaveAnActualSmoothAllClockAngularTransitionOnTheClosedQuadrantWithTheCorrectInverseAndTripleLawR3
open Set Function Filter Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

def chargedGaussianAngleProjection:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
def chargedGaussianAngleInjection:Ω→L[ℝ]E:=
 (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (eAxis 2)+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (eAxis 3)
def chargedGaussianNativeAngularChange (i k:C)(u:Ω):Ω:=chartAt Ω k ((chartAt Ω i).symm u)

def chargedTrueScreenH {O:Set E}(A:ActualSmoothNHWrittenData O)(z:E)(u:Ω):ℝ:=A.h₁ z*u.1+A.h₂ z*u.2
def chargedTrueScreenG {O:Set E}(A:ActualSmoothNHWrittenData O)(z:E)(u v:Ω):ℝ:=
 A.a z*u.1*v.1+A.b z*(u.1*v.2+u.2*v.1)+A.c z*u.2*v.2
def chargedTrueScreenArea (u v:Ω):ℝ:=u.1*v.2-u.2*v.1

private theorem chartBBlocks {O:Set E}(A:ActualSmoothNHWrittenData O)(z:E)(u v:Ω):
 chartB A.metric z (eAxis 0) (eAxis 0)=(axisRead 1 z)^2*A.ellV z ∧
 chartB A.field z (eAxis 0) (eAxis 1)= -A.ψ z ∧
 chartB A.metric z (eAxis 0) (chargedGaussianAngleInjection u)=axisRead 1 z*chargedTrueScreenH A z u ∧
 chartB A.metric z (chargedGaussianAngleInjection u) (chargedGaussianAngleInjection v)=chargedTrueScreenG A z u v ∧
 chartB A.field z (chargedGaussianAngleInjection u) (chargedGaussianAngleInjection v)=A.ζ z*chargedTrueScreenArea u v:=by
 have inj (w:Ω):chargedGaussianAngleInjection w=w.1 • eAxis 2 + w.2 • eAxis 3 := rfl
 simp only [inj,map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,chartB_axes]
 have g00 : A.metric z 0 0 = axisRead 1 z*(axisRead 1 z*A.ellV z) := rfl
 have g02 : A.metric z 0 2 = axisRead 1 z*A.h₁ z := rfl
 have g03 : A.metric z 0 3 = axisRead 1 z*A.h₂ z := rfl
 have g22 : A.metric z 2 2 = A.a z := rfl
 have g23 : A.metric z 2 3 = A.b z := rfl
 have g32 : A.metric z 3 2 = A.b z := rfl
 have g33 : A.metric z 3 3 = A.c z := rfl
 have f01 : A.field z 0 1 = -A.ψ z := rfl
 have f22 : A.field z 2 2 = 0 := rfl
 have f23 : A.field z 2 3 = A.ζ z := rfl
 have f32 : A.field z 3 2 = -A.ζ z := rfl
 have f33 : A.field z 3 3 = 0 := rfl
 refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [g00,g02,g03,g22,g23,g32,g33,f01,f22,f23,f32,f33,chargedTrueScreenH,chargedTrueScreenG,chargedTrueScreenArea] <;> ring

private theorem physicalGaussianBlocks(i k:C)(z:E)
 (ht:chargedGaussianAngleProjection z∈(chartAt Ω i).target)
 (hs:(chartAt Ω i).symm (chargedGaussianAngleProjection z)∈(chartAt Ω k).source):
 let Φ:=originalGaussianMovingArmChange 0 0 (fun (_:ℝ)(u:C)=>u) i k
 let B:=fderiv ℝ (chargedGaussianNativeAngularChange i k) (chargedGaussianAngleProjection z)
 DifferentiableAt ℝ Φ z ∧ fderiv ℝ Φ z (eAxis 0)=eAxis 0 ∧ fderiv ℝ Φ z (eAxis 1)=eAxis 1 ∧
 ∀u:Ω,fderiv ℝ Φ z (chargedGaussianAngleInjection u)=chargedGaussianAngleInjection (B u):=by
 intro Φ B
 let π:=chargedGaussianAngleProjection
 let L:=chargedGaussianAngleInjection
 let β:=chargedGaussianNativeAngularChange i k
 have dβ:DifferentiableAt ℝ β (π z):=by
   have a:ContMDiffAt 𝓘(ℝ,Ω) PC ∞ (chartAt Ω i).symm (π z):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((chartAt Ω i).open_target.mem_nhds ht)
   have b:ContMDiffAt PC 𝓘(ℝ,Ω) ∞ (chartAt Ω k) ((chartAt Ω i).symm (π z)):=(contMDiffOn_chart (I:=PC) (x:=k)).contMDiffAt ((chartAt Ω k).open_source.mem_nhds hs)
   exact (contMDiffAt_iff_contDiffAt.mp (b.comp (π z) a)).differentiableAt (by simp)
 let T:E→L[ℝ]E:=(axisRead 0).smulRight (eAxis 0)+(axisRead 1).smulRight (eAxis 1)
 have hf:Φ=(fun x=>T x+L (β (π x))):=by
   funext x
   simp only [Φ,originalGaussianMovingArmChange,zero_mul,Real.exp_zero,one_mul,div_one]
   change _= (x 0 • eAxis 0+x 1 • eAxis 1)+((β (π x)).1 • eAxis 2+(β (π x)).2 • eAxis 3)
   rw [add_assoc (x 0 • eAxis 0+x 1 • eAxis 1)];rfl
 have d:HasFDerivAt Φ (T+L.comp (B.comp π)) z:=by
   rw [hf];exact T.hasFDerivAt.add (L.hasFDerivAt.comp z (dβ.hasFDerivAt.comp z π.hasFDerivAt))
 have r₀:π (eAxis 0)=0:=by ext <;> norm_num [π,chargedGaussianAngleProjection,axisRead,eAxis]
 have r₁:π (eAxis 1)=0:=by ext <;> norm_num [π,chargedGaussianAngleProjection,axisRead,eAxis]
 have t₀:T (eAxis 0)=eAxis 0:=by simp [T,axisRead,eAxis]
 have t₁:T (eAxis 1)=eAxis 1:=by simp [T,axisRead,eAxis]
 have tL(u:Ω):T (L u)=0:=by simp [T,L,chargedGaussianAngleInjection,axisRead,eAxis]
 have pL(u:Ω):π (L u)=u:=by ext <;> simp [π,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 refine ⟨d.differentiableAt,?_,?_,?_⟩
 · rw [d.fderiv,_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,r₀,map_zero,map_zero,t₀,add_zero]
 · rw [d.fderiv,_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,r₁,map_zero,map_zero,t₁,add_zero]
 · intro u;rw [d.fderiv,_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,tL,pL,zero_add]

private theorem pullOnVectors (f:E→E)(G:Cov2)(z:E)(d:DifferentiableAt ℝ f z)(u v:E):
 chartB (actualCoordinatePull f G) z u v=chartB G (f z) (fderiv ℝ f z u) (fderiv ℝ f z v):=by
 rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
 simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,chartB_axes,actual_coordinatePull_chartB f G z d]

/-- In a positive radial slice the physical limits of the two four-dimensional
tensors force the metric, drift one-form, electric scalar, magnetic area
form, and radial Einstein scalar to transform on the original angular
surface.  No independent transition law for any coefficient is an input. -/
theorem the_actual_four_dimensional_electrovac_horizon_overlap_pays_all_five_intrinsic_angular_transformation_laws_of_its_same_eight_original_fields
 {U V:Set E}(A:ActualSmoothNHWrittenData U)(D:ActualSmoothNHWrittenData V)
 (i k:C)(z:E)(rad:axisRead 1 z≠0)
 (ht:chargedGaussianAngleProjection z∈(chartAt Ω i).target)
 (hs:(chartAt Ω i).symm (chargedGaussianAngleProjection z)∈(chartAt Ω k).source):
 let Φ:=originalGaussianMovingArmChange 0 0 (fun (_:ℝ)(u:C)=>u) i k
 let B:=fderiv ℝ (chargedGaussianNativeAngularChange i k) (chargedGaussianAngleProjection z)
 A.metric z=actualCoordinatePull Φ D.metric z → A.field z=actualCoordinatePull Φ D.field z →
 A.ellV z=D.ellV (Φ z) ∧ A.ψ z=D.ψ (Φ z) ∧
 (∀u,chargedTrueScreenH A z u=chargedTrueScreenH D (Φ z) (B u)) ∧
 (∀u v,chargedTrueScreenG A z u v=chargedTrueScreenG D (Φ z) (B u) (B v)) ∧
 ∀u v,A.ζ z*chargedTrueScreenArea u v=D.ζ (Φ z)*chargedTrueScreenArea (B u) (B v):=by
 intro Φ B g F
 obtain ⟨p,p₀,p₁,pA⟩:=physicalGaussianBlocks i k z ht hs
 have r:axisRead 1 (Φ z)=axisRead 1 z:=by
   change (Φ z) 1=z 1
   simpa only [Φ,zero_mul,Real.exp_zero,div_one] using (actual_material_arm_change_has_its_literal_four_columns_of_position 0 0 (fun (_:ℝ)(u:C)=>u) i k z).2.1
 have transfer(K K':Cov2)(eq:K z=actualCoordinatePull Φ K' z)(u v:E):
     chartB K z u v=chartB K' (Φ z) (fderiv ℝ Φ z u) (fderiv ℝ Φ z v):=by
   rw [←pullOnVectors Φ K' z p,chartB_eval,chartB_eval,eq]
 have a:=transfer _ _ g (eAxis 0) (eAxis 0)
 have b:=transfer _ _ F (eAxis 0) (eAxis 1)
 rw [p₀,(chartBBlocks A z 0 0).1,(chartBBlocks D (Φ z) 0 0).1,r] at a
 rw [p₀,p₁,(chartBBlocks A z 0 0).2.1,(chartBBlocks D (Φ z) 0 0).2.1] at b
 refine ⟨(mul_right_inj' (pow_ne_zero 2 rad)).mp a,neg_inj.mp b,?_,?_,?_⟩
 · intro u
   have h:=transfer _ _ g (eAxis 0) (chargedGaussianAngleInjection u)
   rw [p₀,pA,(chartBBlocks A z u 0).2.2.1,(chartBBlocks D (Φ z) (B u) 0).2.2.1,r] at h
   exact (mul_right_inj' rad).mp h
 · intro u v
   have h:=transfer _ _ g (chargedGaussianAngleInjection u) (chargedGaussianAngleInjection v)
   rw [pA,pA,(chartBBlocks A z u v).2.2.2.1,(chartBBlocks D (Φ z) (B u) (B v)).2.2.2.1] at h
   exact h
 · intro u v
   have h:=transfer _ _ F (chargedGaussianAngleInjection u) (chargedGaussianAngleInjection v)
   rw [pA,pA,(chartBBlocks A z u v).2.2.2.2,(chartBBlocks D (Φ z) (B u) (B v)).2.2.2.2] at h
   exact h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_four_dimensional_electrovac_horizon_overlap_pays_all_five_intrinsic_angular_transformation_laws_of_its_same_eight_original_fields
