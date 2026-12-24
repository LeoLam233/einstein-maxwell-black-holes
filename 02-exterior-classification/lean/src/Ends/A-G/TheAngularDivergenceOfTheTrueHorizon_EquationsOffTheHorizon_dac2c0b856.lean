import C30RSeatEndsTheDensityEquationOnTheActualChargedScreenDeterminesItsOwnGaussCurvatureAndRemovesEveryDerivativeOfCurvatureFromTheTraceFreeShearOfItsTrueMaterialDriftR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

/-- Agreement only on the actual horizon, not on an open four-dimensional
neighborhood, suffices for differentiating a genuine *angular* component. -/
theorem genuine_angular_differentiation_of_two_physical_fields_agreeing_on_the_horizon_never_requires_equality_in_the_open_four_dimensional_bulk
 {O:Set SpaceTimeModel}(o:IsOpen O)(x:SpaceTimeModel)(hx:x∈O)(ax:axisRead 1 x=0)
 (f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x)
 (eq:∀z∈O,axisRead 1 z=0→f z=g z)(i:Fin 2):
 originalNHNativeAngularDerivative i f x=originalNHNativeAngularDerivative i g x:=by
 let k:=actualNHScreenIx i
 let L:=ContinuousLinearMap.toSpanSingleton ℝ (eAxis k)
 let F:=fun t:ℝ=>x+t • eAxis k
 have curve:HasDerivAt F (eAxis k) 0:=by
   have deriv:=(L.hasFDerivAt (x:=(0:ℝ))).const_add x
   simpa [F,L] using deriv.hasDerivAt
 have at0:F 0=x:=by simp [F]
 have one(s:ℝ):axisRead 1 (F s)=x 1+s*(if (1:Ix4)=k then 1 else 0):=rfl
 have ne:(1:Ix4)≠k:=by fin_cases i <;> decide
 have keep:∀ᶠ s:ℝ in 𝓝 0,F s∈O:=curve.continuousAt.tendsto (o.mem_nhds (at0.symm ▸ hx))
 have same:f ∘ F=ᶠ[𝓝 (0:ℝ)]g ∘ F:=by
   filter_upwards [keep] with s hs
   apply eq _ hs;rw [one,if_neg ne,mul_zero,add_zero];exact ax
 have first:HasFDerivAt f (fderiv ℝ f x) (F 0):=by rw [at0];exact df.hasFDerivAt
 have second:HasFDerivAt g (fderiv ℝ g x) (F 0):=by rw [at0];exact dg.hasFDerivAt
 exact (first.comp_hasDerivAt 0 curve).unique ((second.comp_hasDerivAt 0 curve).congr_of_eventuallyEq same)

/-- Product rule and the genuine trace identity in this screen, for the
actual covariant Hessian and squared covectors occurring in the electrovac
shear formula.  Differentiating a curvature chosen pointwise never enters. -/
theorem the_intrinsic_divergence_of_a_measured_tensor_on_the_true_horizon_differentiates_its_actual_hessian_dyads_and_metric_source_in_the_same_angular_plane
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U)
 (ax:axisRead 1 x=0)(S E:Fin 2→Fin 2→SpaceTimeModel→ℝ)(u v:Fin 2→SpaceTimeModel→ℝ)
 (μ σ:SpaceTimeModel→ℝ)(sd:∀i j,DifferentiableAt ℝ (S i j) x)(ed:∀i j,DifferentiableAt ℝ (E i j) x)
 (ud:∀i,DifferentiableAt ℝ (u i) x)(vd:∀i,DifferentiableAt ℝ (v i) x)
 (md:DifferentiableAt ℝ μ x)(σd:DifferentiableAt ℝ σ x)
 (read:∀z∈U,axisRead 1 z=0→∀i j,S i j z=E i j z+
    μ z*(u i z*u j z-v i z*v j z)+σ z*actualNHScreenCov A.a A.b A.c z i j):
 let h:=actualNHScreenInverse A.a A.b A.c x
 let D:=originalNHNativeAngularDerivative
 let d:=originalNHNativeCovectorDerivative A
 let td:=originalNHNativeTwoTensorDerivative A
 let raise:=originalNHNativeRaised A
 let tr:=fun w=>∑i:Fin 2,∑j:Fin 2,h i j*d w i j x
 ∀b:Fin 2,(∑i:Fin 2,∑j:Fin 2,h i j*td S i j b x)=
  (∑i:Fin 2,∑j:Fin 2,h i j*td E i j b x)+
   (∑i:Fin 2,D i μ x*raise u i x)*u b x-(∑i:Fin 2,D i μ x*raise v i x)*v b x+
   μ x*(tr u*u b x+(∑i:Fin 2,raise u i x*d u i b x)-tr v*v b x-(∑i:Fin 2,raise v i x*d v i b x))+D b σ x:=by
 intro h D d td raise tr b
 let g:=fun j k (z:SpaceTimeModel)=>actualNHScreenCov A.a A.b A.c z j k
 let C:=fun k i j (z:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c z k i j
 let T:=fun i j (z:SpaceTimeModel)=>E i j z+μ z*(u i z*u j z-v i z*v j z)+σ z*g i j z
 have gd(i j:Fin 2):DifferentiableAt ℝ (g i j) x:=((A.screen_entries_smooth i j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have wd(j k:Fin 2):DifferentiableAt ℝ (T j k) x:=
   ((ed j k).add (md.mul (((ud j).mul (ud k)).sub ((vd j).mul (vd k))))).add (σd.mul (gd j k))
 have partials(i j k:Fin 2):D i (S j k) x=D i (T j k) x:=
   genuine_angular_differentiation_of_two_physical_fields_agreeing_on_the_horizon_never_requires_equality_in_the_open_four_dimensional_bulk op x hx ax _ _ (sd _ _) (wd _ _) (fun z hz az=>read z hz az j k) i
 have val(j k:Fin 2):S j k x=T j k x:=read x hx ax j k
 have prod(i j k:Fin 2):D i (T j k) x=D i (E j k) x+
    D i μ x*(u j x*u k x-v j x*v k x)+
    μ x*(D i (u j) x*u k x+u j x*D i (u k) x-D i (v j) x*v k x-v j x*D i (v k) x)+
    D i σ x*g j k x+σ x*D i (g j k) x:=by
   have deriv:=(((ed j k).hasFDerivAt.add (md.hasFDerivAt.mul (((ud j).hasFDerivAt.mul (ud k).hasFDerivAt).sub ((vd j).hasFDerivAt.mul (vd k).hasFDerivAt)))).add (σd.hasFDerivAt.mul (gd j k).hasFDerivAt)).fderiv
   change fderiv ℝ (T j k) x (eAxis (actualNHScreenIx i))=_
   rw [show fderiv ℝ (T j k) x=_ from deriv]
   simp only [D,originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply];ring
 have comp(i j k:Fin 2):D i (g j k) x=∑l:Fin 2,(g l k x*C l i j x+g j l x*C l i k x):=
   the_original_charged_screen_metric_is_parallel_in_its_own_material_angular_coordinates A x hx i j k
 have row(i j k:Fin 2):td S i j k x=td E i j k x+D i μ x*(u j x*u k x-v j x*v k x)+
    μ x*(d u i j x*u k x+u j x*d u i k x-d v i j x*v k x-v j x*d v i k x)+D i σ x*g j k x:=by
   change D i (S j k) x-(∑l:Fin 2,(C l i j x*S l k x+C l i k x*S j l x))=_
   rw [partials,prod,comp]
   simp only [val,T,d,td,originalNHNativeCovectorDerivative,originalNHNativeTwoTensorDerivative,D,C,Fin.sum_univ_two]
   ring
 have inv(k l:Fin 2):(∑j:Fin 2,h k j*g j l x)=(if k=l then 1 else 0):=by
   have det:gncScreenDet (A.a x) (A.b x) (A.c x)≠0:=(A.positive x hx).ne'
   fin_cases k <;> fin_cases l <;> simp [h,g,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
 have rhs:(∑i:Fin 2,(∑j:Fin 2,h i j*g j b x)*D i σ x)=D b σ x:=by simp [inv,ite_mul]
 rw [←rhs]
 simp only [row,tr,raise,originalNHNativeRaised,h,Fin.sum_univ_two]
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_intrinsic_divergence_of_a_measured_tensor_on_the_true_horizon_differentiates_its_actual_hessian_dyads_and_metric_source_in_the_same_angular_plane
