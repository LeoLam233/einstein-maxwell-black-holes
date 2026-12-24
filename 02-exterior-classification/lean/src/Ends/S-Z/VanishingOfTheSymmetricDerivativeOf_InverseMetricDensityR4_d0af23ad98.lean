import C30RSeatEndsTheNativeDivergenceOfARaisedPhysicalScreenCovectorAndTheTrueProductWithItsAngularShearAreTheActualCoordinateFluxOfTheSameMeasuredArea
import C30RSeatEndsTheActualDivergenceOfTheTrueHessianOfTheSameSmoothAngularDensityOnTheChargedScreenEqualsItsOwnLaplacianGradientAndIntrinsicCurvature

open Set Function Filter Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "D" => originalNHNativeAngularDerivative
private theorem productD (i:Fin 2)(f g:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
 D i (fun y=>f y*g y) z=D i f z*g z+f z*D i g z:=by
 change fderiv ℝ (fun y=>f y*g y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=>f y*g y) z=_ from (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring

theorem the_same_vanishing_physical_shear_pays_both_the_true_screen_measure_preservation_and_the_density_Killing_transport_of_every_inverse_metric_entry
 {O:Set E}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(x:E)(hx:x∈O)
 (w:Fin 2→E→ℝ)(wd:∀i,DifferentiableAt ℝ (w i) x)
 (zero:∀i j,originalNHNativeSymmetricDerivative A w i j x=0):
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 let K:=fun i j (z:E)=>ρ z*h i j z
 let v:=originalNHNativeRaised A w
 (∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=0 ∧
 (∀i l,v 0 x*D 0 (K i l) x+v 1 x*D 1 (K i l) x+
    (D 0 (v 0) x+D 1 (v 1) x)*K i l x =
   K 0 l x*D 0 (v i) x+K 1 l x*D 1 (v i) x+K i 0 x*D 0 (v l) x+K i 1 x*D 1 (v l) x):=by
 intro ρ h K v
 let C:=fun k i j=>actualNHScreenChristoffel A.a A.b A.c x k i j
 let d:=originalNHNativeCovectorDerivative A w
 have hs:h 1 0 x=h 0 1 x:=rfl
 have cs(k:Fin 2):C k 1 0=C k 0 1:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A k 1 0) x
 have skew(i j:Fin 2): d i j x+d j i x=0:=by
   have h₀:=zero i j;change (d i j x+d j i x)/2=0 at h₀;linarith
 have z₀:d 0 0 x=0:=by linarith only [skew 0 0]
 have z₁:d 1 1 x=0:=by linarith only [skew 1 1]
 have z₁₀:d 1 0 x= -d 0 1 x:=by linarith only [skew 1 0]
 obtain ⟨vd,dv,div⟩:=the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx w wd
 change ∀a i,D a (v i) x=(∑k:Fin 2,h i k x*d a k x)-(∑k:Fin 2,C i a k*v k x) at dv
 change (∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*d i j x) at div
 have dz:(∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=0:=by rw [div];simp only [Fin.sum_univ_two,z₀,z₁,z₁₀,hs];ring
 have dh(k i l:Fin 2):D k (h i l) x= -(∑m:Fin 2,(C i k m*h m l x+C l k m*h i m x)):=
   the_same_charged_screen_produces_the_angular_derivative_of_each_of_its_own_inverse_metric_slots A op x hx k i l
 have kin(i l:Fin 2):v 0 x*D 0 (h i l) x+v 1 x*D 1 (h i l) x=
    h 0 l x*D 0 (v i) x+h 1 l x*D 1 (v i) x+h i 0 x*D 0 (v l) x+h i 1 x*D 1 (v l) x:=by
   have two(k:Fin 2):k=0 ∨ k=1:=by fin_cases k <;> decide
   rcases two i with hi|hi <;> rcases two l with hl|hl <;> subst i <;> subst l <;> simp only [dv,dh,Fin.sum_univ_two,hs,cs,z₀,z₁,z₁₀] <;> ring
 have rd:DifferentiableAt ℝ ρ x:=(A.screen_volume_smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have hd(i j:Fin 2):DifferentiableAt ℝ (h i j) x:=((A.screen_inverse_entries_smooth i j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have dk(a i l:Fin 2):D a (K i l) x=D a ρ x*h i l x+ρ x*D a (h i l) x:=productD a ρ (h i l) x rd (hd i l)
 refine ⟨dz,?_⟩
 rw [Fin.sum_univ_two,productD 0 ρ (v 0) x rd (vd 0),productD 1 ρ (v 1) x rd (vd 1)] at dz
 intro i l
 simp only [dk,K]
 linear_combination (ρ x)*(kin i l)+(h i l x)*dz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_vanishing_physical_shear_pays_both_the_true_screen_measure_preservation_and_the_density_Killing_transport_of_every_inverse_metric_entry
