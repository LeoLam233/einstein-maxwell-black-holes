import C30RSeatEndsTheInverseOfTheActualPositiveChargedScreenIsParallelAndItsOriginalTraceCommutesWithTheGenuineAngularCovariantDerivative
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

def originalNHNativeRaised {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (w:Fin 2→SpaceTimeModel→ℝ)(i:Fin 2)(z:SpaceTimeModel):ℝ:=
 ∑j:Fin 2,actualNHScreenInverse A.a A.b A.c z i j*w j z
def originalNHNativeNormSquare {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (w:Fin 2→SpaceTimeModel→ℝ)(z:SpaceTimeModel):ℝ:=
 ∑i:Fin 2,∑j:Fin 2,actualNHScreenInverse A.a A.b A.c z i j*w i z*w j z
def originalNHNativeSymmetricDerivative {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (w:Fin 2→SpaceTimeModel→ℝ)(i j:Fin 2)(z:SpaceTimeModel):ℝ:=
 (originalNHNativeCovectorDerivative A w i j z+originalNHNativeCovectorDerivative A w j i z)/2

/-- No frame normalization: differentiate the norm using the same inverse
screen and cancel its two connection terms against those of the measured
covector. The result gives both advection identities used in (density-shear). -/
theorem the_same_original_screen_pays_the_derivative_of_its_own_drift_norm_its_material_advection_and_its_two_shear_legs_before_integrating
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(uo:IsOpen U)(x:SpaceTimeModel)(hx:x∈U)
 (w:Fin 2→SpaceTimeModel→ℝ)(wd:∀i,DifferentiableAt ℝ (w i) x):
 let W:=originalNHNativeRaised A w
 let a:=originalNHNativeNormSquare A w
 let E:=originalNHNativeCovectorDerivative A w
 let S:=originalNHNativeSymmetricDerivative A w
 (∀b:Fin 2,originalNHNativeAngularDerivative b a x=2*∑i:Fin 2,W i x*E b i x) ∧
 (∀b:Fin 2,(∑i:Fin 2,W i x*E i b x)=2*(∑i:Fin 2,W i x*S i b x)-originalNHNativeAngularDerivative b a x/2) ∧
 (∑i:Fin 2,∑j:Fin 2,W i x*W j x*S i j x)=(∑i:Fin 2,W i x*originalNHNativeAngularDerivative i a x)/2:=by
 intro W a E S
 let D:=originalNHNativeAngularDerivative
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let C:=fun k i j z=>actualNHScreenChristoffel A.a A.b A.c z k i j
 have hd(i j:Fin 2):DifferentiableAt ℝ (h i j) x:=((A.screen_inverse_entries_smooth i j).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)
 let t:=fun i j (z:SpaceTimeModel)=>h i j z*w i z*w j z
 have td(i j:Fin 2):DifferentiableAt ℝ (t i j) x:=((hd i j).mul (wd i)).mul (wd j)
 have rules(b i j:Fin 2):D b (t i j) x=D b (h i j) x*w i x*w j x+h i j x*D b (w i) x*w j x+h i j x*w i x*D b (w j) x:=by
   have df:=(((hd i j).hasFDerivAt.mul (wd i).hasFDerivAt).mul (wd j).hasFDerivAt).fderiv
   change fderiv ℝ (fun z=>h i j z*w i z*w j z) x (eAxis (actualNHScreenIx b))=_
   rw [show fderiv ℝ (fun z=>h i j z*w i z*w j z) x=_ from df]
   simp only [D,originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply];ring
 have ds(b:Fin 2):D b a x=∑i:Fin 2,∑j:Fin 2,D b (t i j) x:=by
   have df:=(((td 0 0).hasFDerivAt.add (td 0 1).hasFDerivAt).add ((td 1 0).hasFDerivAt.add (td 1 1).hasFDerivAt)).fderiv
   change fderiv ℝ (fun z=>∑i:Fin 2,∑j:Fin 2,t i j z) x (eAxis (actualNHScreenIx b))=_
   simp only [Fin.sum_univ_two]
   rw [show fderiv ℝ (fun z=>t 0 0 z+t 0 1 z+(t 1 0 z+t 1 1 z)) x=_ from df];rfl
 have dh(b i j:Fin 2):D b (h i j) x= -(∑l:Fin 2,(C i b l x*h l j x+C j b l x*h i l x)):=the_same_charged_screen_produces_the_angular_derivative_of_each_of_its_own_inverse_metric_slots A uo x hx b i j
 have hs:h 1 0 x=h 0 1 x:=rfl
 have norm(b:Fin 2):D b a x=2*∑i:Fin 2,W i x*E b i x:=by
   rw [ds];simp only [rules,dh]
   change (∑i:Fin 2,∑j:Fin 2,(-(∑l:Fin 2,(C i b l x*h l j x+C j b l x*h i l x))*w i x*w j x+h i j x*D b (w i) x*w j x+h i j x*w i x*D b (w j) x))=
     2*∑i:Fin 2,(∑j:Fin 2,h i j x*w j x)*(D b (w i) x-∑k:Fin 2,C k b i x*w k x)
   simp only [Fin.sum_univ_two,hs];ring
 refine ⟨norm,?_,?_⟩
 · intro b
   change _=2*(∑i:Fin 2,W i x*((E i b x+E b i x)/2))-D b a x/2
   rw [norm];simp only [Fin.sum_univ_two];ring
 · change (∑i:Fin 2,∑j:Fin 2,W i x*W j x*((E i j x+E j i x)/2))=(∑i:Fin 2,W i x*D i a x)/2
   simp only [norm,Fin.sum_univ_two];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_screen_pays_the_derivative_of_its_own_drift_norm_its_material_advection_and_its_two_shear_legs_before_integrating
