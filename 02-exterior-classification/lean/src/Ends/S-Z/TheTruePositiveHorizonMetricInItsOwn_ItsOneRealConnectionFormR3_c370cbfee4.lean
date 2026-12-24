import C30RSeatEndsTheIntrinsicCurvatureOfTheSameChargedHorizonScreenComputesTheActualContractedSecondDerivativeCommutatorInItsOriginalAngularCoordinatesR2
open Set Filter Function Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "D" => originalNHNativeAngularDerivative
def originalAngularOrthonormalCovectorZero {U:Set E}(A:ActualSmoothNHWrittenData U)(i:Fin 2)(z:E):ℝ:=
 if i=0 then Real.sqrt (A.a z) else A.b z/Real.sqrt (A.a z)
def originalAngularOrthonormalCovectorOne {U:Set E}(A:ActualSmoothNHWrittenData U)(i:Fin 2)(z:E):ℝ:=
 if i=0 then 0 else Real.sqrt (gncScreenDet (A.a z) (A.b z) (A.c z))/Real.sqrt (A.a z)
def originalAngularOrthonormalConnection {U:Set E}(A:ActualSmoothNHWrittenData U)(i:Fin 2)(z:E):ℝ:=
 originalNHNativeCovectorDerivative A (originalAngularOrthonormalCovectorOne A) i 0 z/Real.sqrt (A.a z)

theorem the_true_cholesky_rows_of_the_positive_original_horizon_screen_are_a_smooth_orthonormal_coframe_for_the_same_physical_metric
 {U:Set E}(A:ActualSmoothNHWrittenData U)(pos:∀z∈U,0<A.a z):
 let e:=originalAngularOrthonormalCovectorZero A;let f:=originalAngularOrthonormalCovectorOne A
 (∀i,ContDiffOn ℝ ∞ (e i) U ∧ ContDiffOn ℝ ∞ (f i) U) ∧
 ∀z∈U,0<e 0 z ∧ f 0 z=0 ∧ 0<f 1 z ∧
 (∀i j,e i z*e j z+f i z*f j z=actualNHScreenCov A.a A.b A.c z i j):=by
 intro e f
 let s:=fun z=>Real.sqrt (A.a z)
 let d:=actualNHScreenDensity A.a A.b A.c
 have ss:ContDiffOn ℝ ∞ s U:=A.aC.sqrt (fun z hz=>(pos z hz).ne')
 have sn(z:E)(hz:z∈U):0<s z:=Real.sqrt_pos.mpr (pos z hz)
 have dn(z:E)(hz:z∈U):0<d z:=Real.sqrt_pos.mpr (A.positive z hz)
 constructor
 · intro i;fin_cases i
   · exact ⟨ss,contDiffOn_const⟩
   · exact ⟨A.bC.div ss (fun z hz=>(sn z hz).ne'),A.screen_volume_smooth.div ss (fun z hz=>(sn z hz).ne')⟩
 · intro z hz
   have s2:s z^2=A.a z:=Real.sq_sqrt (pos z hz).le
   have d2:d z^2=A.a z*A.c z-(A.b z)^2:=Real.sq_sqrt (A.positive z hz).le
   refine ⟨sn z hz,rfl,div_pos (dn z hz) (sn z hz),?_⟩
   intro i j;fin_cases i <;>fin_cases j
   · change s z*s z+0*0=A.a z;nlinarith only [s2]
   · change s z*(A.b z/s z)+0*(d z/s z)=A.b z;field_simp [(sn z hz).ne'] <;> ring
   · change (A.b z/s z)*s z+(d z/s z)*0=A.b z;field_simp [(sn z hz).ne'] <;> ring
   · change (A.b z/s z)*(A.b z/s z)+(d z/s z)*(d z/s z)=A.c z
     field_simp [(sn z hz).ne'];nlinarith only [d2,congrArg (fun t:ℝ=>t*A.c z) s2]

private theorem metricD {U:Set E}(A:ActualSmoothNHWrittenData U)(x:E)(hx:x∈U)(t i j:Fin 2):
 D t (fun z=>actualNHScreenCov A.a A.b A.c z i j) x=
   ∑k:Fin 2,(actualNHScreenCov A.a A.b A.c x j k*actualNHScreenChristoffel A.a A.b A.c x k t i+actualNHScreenCov A.a A.b A.c x i k*actualNHScreenChristoffel A.a A.b A.c x k t j):=by
 let g:=fun (i j:Fin 2)(z:E)=>actualNHScreenCov A.a A.b A.c z i j
 let C:=fun (k i j:Fin 2)(z:E)=>actualNHScreenChristoffel A.a A.b A.c z k i j
 let low:=fun (k i j:Fin 2)(z:E)=>actualNHActualScreenLowerConnection A.a A.b A.c z k i j
 have sym(i j:Fin 2):g i j=g j i:=by fin_cases i <;> fin_cases j <;> rfl
 have lower(z:E)(hz:z∈U)(n i j:Fin 2):
   g n 0 z*C 0 i j z+g n 1 z*C 1 i j z=low n i j z/2:=by
   have det:gncScreenDet (A.a z) (A.b z) (A.c z)≠0:=(A.positive z hz).ne'
   let L:=fun n:Fin 2=>low n i j z
   change g n 0 z*((∑l:Fin 2,actualNHScreenInverse A.a A.b A.c z 0 l*L l)/2)+g n 1 z*((∑l:Fin 2,actualNHScreenInverse A.a A.b A.c z 1 l*L l)/2)=L n/2
   fin_cases n <;> simp [g,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
 have left:=lower x hx j t i;have right:=lower x hx i t j
 have lo:low j t i x+low i t j x=2*D t (g i j) x:=by
   change (D t (g j i) x+D i (g j t) x-D j (g t i) x)+(D t (g i j) x+D j (g i t) x-D i (g t j) x)=_
   rw [sym j i,sym t i,sym t j];ring
 change D t (g i j) x=∑k:Fin 2,(g j k x*C k t i x+g i k x*C k t j x)
 rw [Fin.sum_univ_two];linarith only [left,right,lo]

/-- In the actual positive Cholesky coframe the true metric connection has
only one real skew coefficient, obtained from the original Christoffels. -/
theorem the_full_covariant_derivatives_of_both_real_orthonormal_rows_are_rotations_by_the_one_actual_physical_angular_connection
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(pos:∀z∈U,0<A.a z):
 let e:=originalAngularOrthonormalCovectorZero A;let f:=originalAngularOrthonormalCovectorOne A
 let om:=originalAngularOrthonormalConnection A;let d:=originalNHNativeCovectorDerivative A
 (∀i,ContDiffOn ℝ ∞ (om i) U) ∧ ∀x∈U,∀i j,d e i j x= -om i x*f j x ∧ d f i j x=om i x*e j x:=by
 intro e f om d
 obtain ⟨reg,body⟩:=the_true_cholesky_rows_of_the_positive_original_horizon_screen_are_a_smooth_orthonormal_coframe_for_the_same_physical_metric A pos
 have cs(i j:Fin 2):ContDiffOn ℝ ∞ (d f i j) U:=by
   change ContDiffOn ℝ ∞ (fun z=>D i (f j) z-∑l:Fin 2,actualNHScreenChristoffel A.a A.b A.c z l i j*f l z) U
   simp only [Fin.sum_univ_two]
   exact (actual_chartPartial_smoothCoefficients _ U op (reg j).2 _).sub (((A.screen_connection_smooth op 0 i j).mul (reg 0).2).add ((A.screen_connection_smooth op 1 i j).mul (reg 1).2))
 refine ⟨fun i=>(cs i 0).div (reg 0).1 (fun z hz=>(body z hz).1.ne'),?_⟩
 intro x hx i j
 let g:=fun (m n:Fin 2)(z:E)=>actualNHScreenCov A.a A.b A.c z m n
 let C:=fun (l m n:Fin 2)(z:E)=>actualNHScreenChristoffel A.a A.b A.c z l m n
 have re(k:Fin 2):DifferentiableAt ℝ (e k) x:=((reg k).1.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have rf(k:Fin 2):DifferentiableAt ℝ (f k) x:=((reg k).2.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have lie(m n:Fin 2):(d e i m x)*e n x+e m x*(d e i n x)+(d f i m x)*f n x+f m x*(d f i n x)=0:=by
   have germ:(fun z=>e m z*e n z+f m z*f n z)=ᶠ[𝓝 x](g m n):=by filter_upwards [op.mem_nhds hx] with z hz;exact (body z hz).2.2.2 m n
   have diff: (D i (e m) x*e n x+e m x*D i (e n) x)+(D i (f m) x*f n x+f m x*D i (f n) x)=D i (g m n) x:=by
     have raw:=((re m).hasFDerivAt.mul (re n).hasFDerivAt).add ((rf m).hasFDerivAt.mul (rf n).hasFDerivAt)
     have eq:=DFunLike.congr_fun (raw.fderiv.symm.trans (germ.fderiv_eq (𝕜:=ℝ))) (eAxis (actualNHScreenIx i))
     simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul] at eq ⊢
     linear_combination eq
   have metric:=metricD A x hx i m n
   change D i (g m n) x=∑l:Fin 2,(g n l x*C l i m x+g m l x*C l i n x) at metric
   have gr(m n:Fin 2):g m n x=e m x*e n x+f m x*f n x:=((body x hx).2.2.2 m n).symm
   simp only [Fin.sum_univ_two,gr] at metric
   change (D i (e m) x-(∑l:Fin 2,C l i m x*e l x))*e n x+e m x*(D i (e n) x-(∑l:Fin 2,C l i n x*e l x))+(D i (f m) x-(∑l:Fin 2,C l i m x*f l x))*f n x+f m x*(D i (f n) x-(∑l:Fin 2,C l i n x*f l x))=0
   simp only [Fin.sum_univ_two];linear_combination diff+metric
 obtain ⟨s,u₀,t,_⟩:=body x hx
 change 0<e 0 x at s
 change f 0 x=0 at u₀
 change 0<f 1 x at t
 have at0:d e i 0 x=0:=by
   have eq:=lie 0 0;rw [u₀] at eq
   have z:(d e i 0 x)*e 0 x=0:=by linarith only [eq]
   exact (mul_eq_zero.mp z).resolve_right s.ne'
 have den:om i x=(d f i 0 x)/(e 0 x):=rfl
 have df0:d f i 0 x=om i x*e 0 x:=by rw [den,div_mul_cancel₀ _ s.ne']
 have d01:d e i 1 x= -om i x*f 1 x:=by
   have tm:=lie 0 1;rw [at0,u₀,df0] at tm
   apply (mul_left_cancel₀ s.ne')
   linear_combination tm
 have d11:d f i 1 x=om i x*e 1 x:=by
   have tm:=lie 1 1;rw [d01] at tm
   apply (mul_left_cancel₀ t.ne')
   linear_combination tm/2
 fin_cases j
 · change (d e i 0 x= -om i x*f 0 x) ∧ d f i 0 x=om i x*e 0 x
   exact ⟨by rw [at0,u₀,mul_zero],df0⟩
 · exact ⟨d01,d11⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_cholesky_rows_of_the_positive_original_horizon_screen_are_a_smooth_orthonormal_coframe_for_the_same_physical_metric
#print axioms EMClassification.C30RSeatEnds.the_full_covariant_derivatives_of_both_real_orthonormal_rows_are_rotations_by_the_one_actual_physical_angular_connection
