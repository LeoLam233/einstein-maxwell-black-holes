import integration_tod3.RestActualMaxwellSpatialPDE
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4
import TOD4_DEGENERATE_END_ACTUAL_NH_DENSITY_SHEAR_IDENTITIES_R2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

/-- Native two angular differentiations in the very chart of the physical limit. -/
private def D₂ (i:Fin 2)(f:SpaceTimeModel→ℝ)(x:SpaceTimeModel):ℝ:=
 chartPartial f x (actualNHScreenIx i)

private theorem D₂_sum_products (p q r s : Fin 2 → SpaceTimeModel → ℝ)(x:SpaceTimeModel)
 (pd:∀k,DifferentiableAt ℝ (p k) x)(qd:∀k,DifferentiableAt ℝ (q k) x)
 (rd:∀k,DifferentiableAt ℝ (r k) x)(sd:∀k,DifferentiableAt ℝ (s k) x)(j:Fin 2):
 D₂ j (fun z=>∑k:Fin 2,(p k z*q k z+r k z*s k z)) x=
 ∑k:Fin 2,(D₂ j (p k) x*q k x+p k x*D₂ j (q k) x+
 (D₂ j (r k) x*s k x+r k x*D₂ j (s k) x)):=by
 have a(k:Fin 2):=(((pd k).hasFDerivAt.mul (qd k).hasFDerivAt).add ((rd k).hasFDerivAt.mul (sd k).hasFDerivAt))
 have eq:=((a 0).add (a 1)).fderiv
 simp only [Fin.sum_univ_two,D₂,chartPartial]
 rw [show fderiv ℝ (fun z=>p 0 z*q 0 z+r 0 z*s 0 z+(p 1 z*q 1 z+r 1 z*s 1 z)) x=_ from eq]
 simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
 ring

/-- The factor is obtained from the original Christoffels, not supplied
as a separate Gauss curvature or a replacement two-dimensional metric. -/
theorem every_true_native_two_dimensional_horizon_metric_has_a_single_physical_scalar_curvature_in_all_four_of_its_own_screen_Ricci_entries
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(uo:IsOpen U)(x:SpaceTimeModel)(hx:x∈U):
 ∃K:ℝ,∀i j:Fin 2,actualNHNativeScreenRicci A.a A.b A.c x i j=K*actualNHScreenCov A.a A.b A.c x i j:=by
 let g:=fun (i j:Fin 2)(z:SpaceTimeModel)=>actualNHScreenCov A.a A.b A.c z i j
 let C:=fun (k i j:Fin 2)(z:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c z k i j
 let low:=fun (k i j:Fin 2)(z:SpaceTimeModel)=>actualNHActualScreenLowerConnection A.a A.b A.c z k i j
 have sym (i j:Fin 2):g i j=g j i:=by fin_cases i <;> fin_cases j <;> rfl
 have tors(k i j:Fin 2):C k i j=C k j i:=by
   funext z;unfold C actualNHScreenChristoffel;congr 1
   apply Finset.sum_congr rfl
   intro m hm;congr 1
   change D₂ i (g m j) z+D₂ j (g m i) z-D₂ m (g i j) z=D₂ j (g m i) z+D₂ i (g m j) z-D₂ m (g j i) z
   rw [sym i j];ring
 have lower(z)(hz:z∈U)(n i j:Fin 2):
   g n 0 z*C 0 i j z+g n 1 z*C 1 i j z=low n i j z/2:=by
   have det:gncScreenDet (A.a z) (A.b z) (A.c z)≠0:=(A.positive z hz).ne'
   let L:=fun n:Fin 2=>low n i j z
   change g n 0 z*((∑l:Fin 2,actualNHScreenInverse A.a A.b A.c z 0 l*L l)/2)+g n 1 z*((∑l:Fin 2,actualNHScreenInverse A.a A.b A.c z 1 l*L l)/2)=L n/2
   fin_cases n <;> simp [g,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
 have compa(t i j:Fin 2)(z)(hz:z∈U):D₂ t (g i j) z=
    ∑k:Fin 2,(g j k z*C k t i z+g i k z*C k t j z):=by
   have left:=lower z hz j t i;have right:=lower z hz i t j
   have lo:low j t i z+low i t j z=2*D₂ t (g i j) z:=by
     change (D₂ t (g j i) z+D₂ i (g j t) z-D₂ j (g t i) z)+(D₂ t (g i j) z+D₂ j (g i t) z-D₂ i (g t j) z)=_
     rw [sym j i,sym t i,sym t j];ring
   rw [Fin.sum_univ_two];linarith only [left,right,lo]
 have gd(i j:Fin 2):DifferentiableAt ℝ (g i j) x:=((A.screen_entries_smooth i j).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)
 have cd(k i j:Fin 2):DifferentiableAt ℝ (C k i j) x:=((A.screen_connection_smooth uo k i j).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)
 have twice(a b i j:Fin 2):D₂ a (D₂ b (g i j)) x=
   ∑k:Fin 2,(D₂ a (g j k) x*C k b i x+g j k x*D₂ a (C k b i) x+
    (D₂ a (g i k) x*C k b j x+g i k x*D₂ a (C k b j) x)):=by
   have ag:(D₂ b (g i j))=ᶠ[𝓝 x](fun z=>∑k:Fin 2,(g j k z*C k b i z+g i k z*C k b j z)):=
     by filter_upwards [uo.mem_nhds hx] with z hz using compa b i j z hz
   change fderiv ℝ _ x (eAxis (actualNHScreenIx a))=_
   rw [ag.fderiv_eq]
   exact D₂_sum_products (g j) (fun k=>C k b i) (g i) (fun k=>C k b j) x (gd j) (fun k=>cd k b i) (gd i) (fun k=>cd k b j) a
 let B:=fun (k i:Fin 2)=>D₂ 0 (C k 1 i) x-D₂ 1 (C k 0 i) x+
          ∑l:Fin 2,(C k 0 l x*C l 1 i x-C k 1 l x*C l 0 i x)
 have skew(i j:Fin 2):g j 0 x*B 0 i+g j 1 x*B 1 i+(g i 0 x*B 0 j+g i 1 x*B 1 j)=0:=by
   have commute:D₂ 0 (D₂ 1 (g i j)) x =D₂ 1 (D₂ 0 (g i j)) x:=
     EMClassification.Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ x (((A.screen_entries_smooth i j).contDiffAt (uo.mem_nhds hx)).of_le (by simp)) _ _
   rw [twice,twice] at commute
   simp only [Fin.sum_univ_two] at commute
   simp only [compa _ _ _ x hx,Fin.sum_univ_two] at commute
   have sym10:=congrFun (sym 1 0) x
   simp only [B,Fin.sum_univ_two,sym10] at commute ⊢
   linear_combination commute
 have rs(i j:Fin 2):actualNHNativeScreenRicci A.a A.b A.c x i j=(if j=0 then -B 1 i else B 0 i):=by
   change ((∑k:Fin 2,D₂ k (C k i j) x)-(∑k:Fin 2,D₂ j (C k i k) x))+
     (∑k:Fin 2,∑l:Fin 2,(C k k l x*C l i j x-C k j l x*C l i k x))=_
   have t(k:Fin 2):C k 1 0=C k 0 1:=tors k 1 0
   fin_cases i <;> fin_cases j <;> simp [B,Fin.sum_univ_two,t] <;> ring
 have det: g 0 0 x*g 1 1 x-(g 0 1 x)^2 ≠0:=(A.positive x hx).ne'
 have aa:g 0 0 x≠0:=by
   intro a
   have h:0<g 0 0 x*g 1 1 x-(g 0 1 x)^2:=A.positive x hx
   rw [a,zero_mul,zero_sub] at h
   linarith only [h,sq_nonneg (g 0 1 x)]
 have u:=skew 0 0;have v:=skew 0 1;have w:=skew 1 1
 have sg:g 1 0 x=g 0 1 x:=congrFun (sym 1 0) x
 rw [sg] at v w
 have trace:(g 0 0 x*g 1 1 x-(g 0 1 x)^2)*(B 0 0+B 1 1)=0:=by
   linear_combination (g 1 1 x)/2*u+(g 0 0 x)/2*w-(g 0 1 x)*v
 have tr: B 0 0+B 1 1=0:=(mul_eq_zero.mp trace).resolve_left det
 refine ⟨-(B 1 0)/(g 0 0 x),fun i j=>?_⟩
 rw [rs]
 change (if j=0 then -B 1 i else B 0 i)= -(B 1 0)/(g 0 0 x)*g i j x
 have either (k:Fin 2):k=0 ∨ k=1:=by fin_cases k <;> decide
 rcases either i with hi|hi <;> rcases either j with hj|hj <;> subst i <;> subst j <;> norm_num [sg] <;> field_simp [aa]
 all_goals first | ring1 | linear_combination (norm := ring1) u/2 | linear_combination (norm := ring1) -(g 0 0 x)*tr+u/2 | linear_combination (norm := ring1) v-(g 0 1 x)*tr
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_native_two_dimensional_horizon_metric_has_a_single_physical_scalar_curvature_in_all_four_of_its_own_screen_Ricci_entries
