import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4
import TOD4_DEGENERATE_END_ACTUAL_NH_DENSITY_SHEAR_IDENTITIES_R2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

/-- Screen gradient and symmetric connection on the very angular rows of the charged limiting tensor. -/
def originalNHScreenGradient (f:SpaceTimeModel→ℝ)(i:Fin 2)(x:SpaceTimeModel):ℝ:=
 chartPartial f x (actualNHScreenIx i)

def originalNHSymmetricConnection {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (w:Fin 2→SpaceTimeModel→ℝ)(x:SpaceTimeModel)(i j:Fin 2):ℝ:=
 (originalNHScreenGradient (w j) i x+originalNHScreenGradient (w i) j x)/2-
 ∑k:Fin 2,actualNHScreenChristoffel A.a A.b A.c x k i j*w k x

/-- No new h, W, or Hessian tensor is input. The actual source-free equations and
the genuine screen connection determine the shear of dΓ+Γ h. -/
theorem the_actual_covariant_symmetric_derivative_of_the_true_electrovac_drift_is_the_hessian_and_energy_of_its_own_positive_density
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(o:IsOpen U)(x:SpaceTimeModel)(xin:x∈U)
 (axis:axisRead 1 x=0)(Einstein:∀i j,ricci A.metric x i j=2*emStress A.metric A.field x i j)
 (Maxwell:∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) x i j k=0)
 (Γ:SpaceTimeModel→ℝ)(smooth:ContDiffOn ℝ ∞ Γ U)(pos:0<Γ x):
 let p:=originalNHScreenGradient Γ
 let h:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i y=>p i y+Γ y*h i y
 let H:=originalNHSymmetricConnection A p x
 let S:=originalNHSymmetricConnection A W x
 let P:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ x
 ∀i j:Fin 2,S i j=H i j+(W i x*W j x-p i x*p j x)/(2*Γ x)+
 Γ x*(P*actualNHScreenCov A.a A.b A.c x i j-actualNHNativeScreenRicci A.a A.b A.c x i j):=by
 intro p h W H S P i j
 have eqn:=(A.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations o x xin axis Einstein Maxwell).1 i j
 have dΓ:DifferentiableAt ℝ Γ x:=(smooth.contDiffAt (o.mem_nhds xin)).differentiableAt (by simp)
 have dh(k:Fin 2):DifferentiableAt ℝ (h k) x:=((A.screen_h_smooth k).contDiffAt (o.mem_nhds xin)).differentiableAt (by simp)
 have dp(k:Fin 2):DifferentiableAt ℝ (p k) x:=
   ((actual_chartPartial_smoothCoefficients Γ U o smooth (actualNHScreenIx k)).contDiffAt (o.mem_nhds xin)).differentiableAt (by simp)
 have prod(k l:Fin 2):originalNHScreenGradient (W l) k x=
   originalNHScreenGradient (p l) k x+p k x*h l x+Γ x*originalNHScreenGradient (h l) k x:=by
   have ff:=((dp l).hasFDerivAt.add (dΓ.hasFDerivAt.mul (dh l).hasFDerivAt)).fderiv
   change fderiv ℝ (p l+Γ*h l) x (eAxis (actualNHScreenIx k))=_
   rw [ff]
   simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
   change _=fderiv ℝ (p l) x (eAxis (actualNHScreenIx k))+fderiv ℝ Γ x (eAxis (actualNHScreenIx k))*h l x+Γ x*fderiv ℝ (h l) x (eAxis (actualNHScreenIx k))
   ring
 have connection:S i j=H i j+(p i x*h j x+h i x*p j x)/2+Γ x*actualNHScreenSymmetricCovDerivative A.h₁ A.h₂ A.a A.b A.c x i j:=by
   unfold S H originalNHSymmetricConnection
   rw [prod,prod]
   simp only [Fin.sum_univ_two,W,actualNHScreenSymmetricCovDerivative,h,originalNHScreenGradient]
   ring
 change actualNHNativeScreenRicci A.a A.b A.c x i j=h i x*h j x/2-actualNHScreenSymmetricCovDerivative A.h₁ A.h₂ A.a A.b A.c x i j+P*actualNHScreenCov A.a A.b A.c x i j at eqn
 rw [connection,eqn]
 unfold W
 field_simp [pos.ne']
 <;>ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_covariant_symmetric_derivative_of_the_true_electrovac_drift_is_the_hessian_and_energy_of_its_own_positive_density
