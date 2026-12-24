import C30RSeatEndsTheDensityEquationOnTheActualChargedScreenDeterminesItsOwnGaussCurvatureAndRemovesEveryDerivativeOfCurvatureFromTheTraceFreeShearOfItsTrueMaterialDriftR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section

private theorem nh_flux_product
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z*g z) x=
 originalNHNativeAngularDerivative i f x*g x+f x*originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z*g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z*g z) x=_ from d]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 ring
private theorem nh_flux_sub
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z-g z) x=originalNHNativeAngularDerivative i f x-originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.sub dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z-g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z-g z) x=_ from d];rfl
/-- Differentiate the square of the genuine screen area, and use metric
compatibility of its own angular connection.  The resulting identity for
the Cartesian density of any actual angular flux is the local input to
Stokes; it is not a hypothesis about the integral of a current. -/
theorem the_measured_volume_density_of_the_true_electrovac_horizon_screen_owns_its_trace_connection_and_converts_each_real_angular_vector_divergence_into_a_local_flux
 {O:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(x:SpaceTimeModel)(hx:x∈O):
 let D:=originalNHNativeAngularDerivative
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let C:=fun i j k=>actualNHScreenChristoffel A.a A.b A.c x i j k
 (∀i:Fin 2,D i ρ x=ρ x*(∑j:Fin 2,C j i j)) ∧
 ∀V:Fin 2→SpaceTimeModel→ℝ,(∀i,DifferentiableAt ℝ (V i) x)→
 (∑i:Fin 2,D i (fun z=>ρ z*V i z) x)=ρ x*(∑i:Fin 2,(D i (V i) x+(∑j:Fin 2,C j i j)*V i x)):=by
 intro D ρ C
 have sm(f:SpaceTimeModel→ℝ)(fs:ContDiffOn ℝ ∞ f O):DifferentiableAt ℝ f x:=(fs.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have dr:=sm ρ A.screen_volume_smooth
 have ds(z:SpaceTimeModel)(hz:z∈O):ρ z*ρ z=A.a z*A.c z-A.b z*A.b z:=by
   have v:=Real.sq_sqrt (A.positive z hz).le
   simpa only [ρ,actualNHScreenDensity,gncScreenDet,pow_two] using v
 have cpos:0<ρ x:=Real.sqrt_pos.mpr (A.positive x hx)
 let g:=fun i j z=>actualNHScreenCov A.a A.b A.c z i j
 have comp(i p q:Fin 2):D i (g p q) x=∑k:Fin 2,(g k q x*C k i p+g p k x*C k i q):=
   the_original_charged_screen_metric_is_parallel_in_its_own_material_angular_coordinates A x hx i p q
 have vol(i:Fin 2):D i ρ x=ρ x*(∑j:Fin 2,C j i j):=by
   have localEq:(fun z=>ρ z*ρ z)=ᶠ[𝓝 x](fun z=>A.a z*A.c z-A.b z*A.b z):=by
     filter_upwards [op.mem_nhds hx] with z hz using ds z hz
   have left:D i (fun z=>ρ z*ρ z) x=D i (fun z=>A.a z*A.c z-A.b z*A.b z) x:=by
     change fderiv ℝ _ x _=fderiv ℝ _ x _;rw [localEq.fderiv_eq]
   have da:=sm A.a A.aC;have db:=sm A.b A.bC;have dc:=sm A.c A.cC
   rw [show D i (fun z=>ρ z*ρ z) x=_ from nh_flux_product i x ρ ρ dr dr,
       show D i (fun z=>A.a z*A.c z-A.b z*A.b z) x=_ from nh_flux_sub i x _ _ (da.mul dc) (db.mul db),
       nh_flux_product i x A.a A.c da dc,nh_flux_product i x A.b A.b db db] at left
   have low0:D i A.a x=2*(A.a x*C 0 i 0+A.b x*C 1 i 0):=by
     have l:=comp i 0 0;rw [Fin.sum_univ_two] at l
     change D i A.a x=(A.a x*C 0 i 0+A.a x*C 0 i 0)+(A.b x*C 1 i 0+A.b x*C 1 i 0) at l
     rw [l];ring
   have low1:D i A.b x=A.b x*C 0 i 0+A.a x*C 0 i 1+A.c x*C 1 i 0+A.b x*C 1 i 1:=by
     have l:=comp i 0 1;rw [Fin.sum_univ_two] at l
     change D i A.b x=(A.b x*C 0 i 0+A.a x*C 0 i 1)+(A.c x*C 1 i 0+A.b x*C 1 i 1) at l
     rw [l];ring
   have low2:D i A.c x=2*(A.b x*C 0 i 1+A.c x*C 1 i 1):=by
     have l:=comp i 1 1;rw [Fin.sum_univ_two] at l
     change D i A.c x=(A.b x*C 0 i 1+A.b x*C 0 i 1)+(A.c x*C 1 i 1+A.c x*C 1 i 1) at l
     rw [l];ring
   change D i ρ x*ρ x+ρ x*D i ρ x=(D i A.a x*A.c x+A.a x*D i A.c x)-(D i A.b x*A.b x+A.b x*D i A.b x) at left
   rw [low0,low1,low2] at left
   rw [Fin.sum_univ_two]
   apply (mul_right_cancel₀ (show 2*ρ x≠0 from mul_ne_zero (by norm_num) cpos.ne'))
   linear_combination left - (2*(C 0 i 0+C 1 i 1))*(ds x hx)
 refine ⟨vol,?_⟩
 intro V vd
 have db(i:Fin 2):D i (fun z=>ρ z*V i z) x=D i ρ x*V i x+ρ x*D i (V i) x:=nh_flux_product i x ρ (V i) dr (vd i)
 simp only [db,vol,Fin.sum_univ_two];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_measured_volume_density_of_the_true_electrovac_horizon_screen_owns_its_trace_connection_and_converts_each_real_angular_vector_divergence_into_a_local_flux
