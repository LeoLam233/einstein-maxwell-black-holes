import C30RSeatEndsTheNormalAndAngularJacobianBlocksOfTheTrueGaussianRechartRecoverItsOriginalDriftMetricElectricScalarAndMagneticAreaOnExactlyTheSameOverlapR3
import C30RSeatEndsThePhysicalCartanAndMaxwellFluxOfAHorizonIsUnchangedOnTrueAngularOverlapsWithoutAnOrientedChartOrTransformationLawForAnySecondDerivative
open Set Function Filter Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4 EMClassification.WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => ℝ×ℝ
local notation "α" => (Y→L[ℝ]ℝ)

def chargedPhysicalPlaneForm (s t:ℝ):α:=
 s • ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ
def chargedPhysicalDrift {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(z:SpaceTimeModel):α:=
 chargedPhysicalPlaneForm (A.h₁ z) (A.h₂ z)
def chargedPhysicalPlaneSharp {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(z:SpaceTimeModel)(η:α):Y:=
 let s:=η (1,0);let t:=η (0,1);let d:=gncScreenDet (A.a z) (A.b z) (A.c z)
 (((A.c z)*s-(A.b z)*t)/d,((A.a z)*t-(A.b z)*s)/d)

private theorem laws (L:α)(q:Y):L q=q.1*L (1,0)+q.2*L (0,1):=by
 have qr : q=q.1 • ((1,0):Y)+q.2 • ((0,1):Y):=by ext <;> simp
 calc
  L q=L (q.1 • ((1,0):Y)+q.2 • ((0,1):Y)):=congrArg L qr
  _=_:=by simp only [map_add,map_smul,smul_eq_mul]

/-- The sharp is paid by the determinant of this same physical screen.
The iff will also prove its actual chart change, not just its formula. -/
theorem the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(z:SpaceTimeModel)(hz:z∈U)(η:α)(v:Y):
 (∀q,chargedTrueScreenG A z v q=η q) ↔ v=chargedPhysicalPlaneSharp A z η:=by
 have det:(A.a z)*(A.c z)-(A.b z)^2≠0:=(A.positive z hz).ne'
 constructor
 · intro h
   have f:=h (1,0);have g:=h (0,1)
   simp only [chargedTrueScreenG,Prod.fst,Prod.snd,mul_zero,mul_one,zero_add,add_zero] at f g
   apply Prod.ext
   · change v.1=(_-_) / ((A.a z)*(A.c z)-(A.b z)^2)
     apply (eq_div_iff det).mpr;linear_combination (A.c z)*f-(A.b z)*g
   · change v.2=(_-_) / ((A.a z)*(A.c z)-(A.b z)^2)
     apply (eq_div_iff det).mpr;linear_combination (A.a z)*g-(A.b z)*f
 · rintro rfl q
   rw [laws η q]
   unfold chargedPhysicalPlaneSharp chargedTrueScreenG gncScreenDet
   field_simp [det]
   <;> ring

/-- A single physical angular scalar Gamma and the material horizon
one-form yield exactly one transported covector, its actual raised vector,
and its squared length. No first- or second-order drift covariance is input. -/
theorem the_original_positive_density_and_the_true_Gaussian_angular_metric_define_the_same_material_weighted_drift_and_norm_in_two_coordinate_readings
 {U U':Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(A':ActualSmoothNHWrittenData U')
 (z z':SpaceTimeModel)(hz:z∈U)(hz':z'∈U')
 (P:Y→Y)(x:Y)(dP:DifferentiableAt ℝ P x)(onto:Surjective (fderiv ℝ P x))
 (Γ Γ':Y→ℝ)(Γread:Γ=ᶠ[𝓝 x] (Γ' ∘ P))(dΓ:DifferentiableAt ℝ Γ' (P x))
 (cross:∀q,chargedTrueScreenH A z q=chargedTrueScreenH A' z' (fderiv ℝ P x q))
 (metric:∀q v,chargedTrueScreenG A z q v=chargedTrueScreenG A' z' (fderiv ℝ P x q) (fderiv ℝ P x v)):
 let L:=fderiv ℝ P x
 let W:=fderiv ℝ Γ x+Γ x • chargedPhysicalDrift A z
 let W':=fderiv ℝ Γ' (P x)+Γ' (P x) • chargedPhysicalDrift A' z'
 let v:=chargedPhysicalPlaneSharp A z W;let v':=chargedPhysicalPlaneSharp A' z' W'
 W=W'.comp L ∧ L v=v' ∧ W v=W' v':=by
 intro L W W' v v'
 have grad:fderiv ℝ Γ x=(fderiv ℝ Γ' (P x)).comp L:=by
   rw [Γread.fderiv_eq,(dΓ.hasFDerivAt.comp x dP.hasFDerivAt).fderiv]
 have G:Γ x=Γ' (P x):=Γread.eq_of_nhds
 have wf(q:Y):W q=W' (L q):=by
   change fderiv ℝ Γ x q+Γ x*chargedTrueScreenH A z q=
     fderiv ℝ Γ' (P x) (L q)+Γ' (P x)*chargedTrueScreenH A' z' (L q)
   rw [grad,ContinuousLinearMap.comp_apply,G,cross]
 have one:W=W'.comp L:=ContinuousLinearMap.ext wf
 have first:∀q,chargedTrueScreenG A z v q=W q:=
   (the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen A z hz W v).2 rfl
 have two:L v=v':=by
   apply (the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen A' z' hz' W' (L v)).1
   intro u
   obtain ⟨q,hq⟩:=onto u
   change L q=u at hq
   rw [←hq,←metric,first,wf]
 exact ⟨one,two,(wf v).trans (congrArg W' two)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen
#print axioms EMClassification.C30RSeatEnds.the_original_positive_density_and_the_true_Gaussian_angular_metric_define_the_same_material_weighted_drift_and_norm_in_two_coordinate_readings
