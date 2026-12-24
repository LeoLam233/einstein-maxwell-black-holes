import C30RTod5TheSameScaledStationaryOuterGraphsObtainTheirCommonFirstHolderJetFromTheirLiteralPressureWithoutAnyHessianPriceR3
import TOD4_SCHAUDER_ACTUAL_PHYSICAL_UNIFORM_HESSIAN_R8

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "V" => SpaceModel
local notation "J" => (SpaceModel×SpaceModel)

private theorem c30rTod5_pair_norm_le_sum (x y p q:V):
    ‖(x,p)-(y,q)‖≤‖x-y‖+‖p-q‖:=by
  change max ‖x-y‖ ‖p-q‖≤_
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- On actual, amplitude-normalized physical balls the retained
coefficient bounds and the genuine graph equation alone give one
interior Hessian price. Neither a uniform second graph derivative
nor any derivative of a secant coefficient is an input. -/
theorem c30rTod5_the_same_rescaled_stationary_pressure_and_bounded_classical_graphs_pay_one_true_central_hessian
    {I:Type*}(F:I→Ix3→J→ℝ)(u:I→V→ℝ)
    (O:Set J)(Oo:IsOpen O)(Ov:Convex ℝ O)
    (L:NNReal)(b ell B:ℝ)(b0:0≤b)(ep:0<ell)(B0:0≤B)
    (us:∀a,ContDiffOn ℝ 2 (u a) (ball 0 2))
    (ud:∀a x,x∈ball (0:V) 2→‖fderiv ℝ (u a) x‖≤(L:ℝ))
    (ub:∀a x,x∈ball (0:V) 2→|u a x|≤B)
    (room:∀a x,x∈ball (0:V) 2→(x,actualGraphSpatialLiftSlope (u a) x)∈O)
    (fs:∀a i,ContDiffOn ℝ 2 (F a i) O)
    (price:∀a i z,z∈O→‖fderiv ℝ (F a i) z‖≤b)
    (price2:∀a i z,z∈O→‖fderiv ℝ (fderiv ℝ (F a i)) z‖≤b)
    (ellip:∀a z,z∈O→∀v:V,ell*‖v‖^2≤∑i:Ix3,
      (∑j:Ix3,fderiv ℝ (F a i) z (0,endUnitAxis j)*v j)*v i)
    (sym:∀a z,z∈O→∀i j,fderiv ℝ (F a i) z (0,endUnitAxis j)=
      fderiv ℝ (F a j) z (0,endUnitAxis i))
    (law:∀a x,x∈ball (0:V) 2→∑i:Ix3,
      graphDir (endUnitAxis i) (fun y=>F a i (y,actualGraphSpatialLiftSlope (u a) y)) x=0):
    ∃ M≥0,∀ a i j,|graphCoreHessian (u a) 0 i j|≤M:=by
  obtain ⟨α,C,ap,a1,C0,jet⟩:=
    c30rTod5_the_same_rescaled_classical_graphs_have_one_uniform_first_holder_jet_before_any_hessian_estimate
      F u O Oo Ov L b ell b0 ep us ud room fs price ellip law
  let R:ℝ:=1/8
  let U:=ball (0:V) R
  let p(a:I):V→V:=actualGraphSpatialLiftSlope (u a)
  let A(a:I):V→Matrix Ix3 Ix3 ℝ:=actualGraphOuterActualSlopePrincipal (F a) (u a)
  let f(a:I):V→ℝ:=fun y=> -actualGraphOuterFixedXFluxDivergence (F a) (y,p a y)
  let D:=b+b*(2+3*C)
  have D0:0≤D:=by dsimp only [D];positivity
  have buf:U⊆ball (0:V) 2:=ball_subset_ball (by norm_num [R])
  have pJet(a:I)(i:Ix3):
      ActualGraphLocalScalarHolderBound U α C (fun x=>p a x i):=by
    have eq:(fun x=>p a x i)=graphDir (endUnitAxis i) (u a):=by
      funext x
      unfold p actualGraphSpatialLiftSlope graphDir
      rw [endUnitAxis_basis]
      rfl
    rw [eq]
    exact jet a i
  have little(x:V)(hx:x∈U)(y:V)(hy:y∈U):‖x-y‖≤2*‖x-y‖^α:=by
    have hx1:‖x‖<R:=by simpa only [U,mem_ball,dist_zero_right] using hx
    have hy1:‖y‖<R:=by simpa only [U,mem_ball,dist_zero_right] using hy
    have n1:‖x-y‖≤1:=(norm_sub_le x y).trans (by norm_num [R] at hx1 hy1;linarith)
    by_cases n0:‖x-y‖=0
    · simp [n0,Real.zero_rpow ap.ne']
    have npos:0<‖x-y‖:=lt_of_le_of_ne (norm_nonneg _) (fun h=>n0 h.symm)
    have h:‖x-y‖^(1:ℝ)≤‖x-y‖^α:=Real.rpow_le_rpow_of_exponent_ge npos n1 a1.le
    rw [Real.rpow_one] at h
    exact h.trans (by nlinarith only [Real.rpow_nonneg npos.le α])
  have Dlip(a:I)(i:Ix3)(x y:J)(hx:x∈O)(hy:y∈O):
      ‖fderiv ℝ (F a i) x-fderiv ℝ (F a i) y‖≤b*‖x-y‖:=by
    have C₁:ContDiffOn ℝ 1 (fderiv ℝ (F a i)) O:=(fs a i).fderiv_of_isOpen Oo (by norm_num)
    exact Ov.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>((C₁ z hz).contDiffAt (Oo.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun z hz=>price2 a i z hz) hy hx
  have angle(a:I)(i:Ix3)(w:J)(w1:‖w‖≤1):
      ActualGraphLocalScalarHolderBound U α D
        (fun y=>fderiv ℝ (F a i) (y,p a y) w):=by
    let g:=fun x:J=>fderiv ℝ (F a i) x w
    have pre(x:V)(hx:x∈U):|g (x,p a x)|≤b:=by
      rw [←Real.norm_eq_abs]
      exact ((fderiv ℝ (F a i) (x,p a x)).le_opNorm w).trans
        ((mul_le_mul_of_nonneg_right (price a i _ (room a x (buf hx))) (norm_nonneg _)).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left w1 b0))
    refine ⟨fun x hx=>(pre x hx).trans (le_add_of_nonneg_right (by positivity)),fun x hx y hy=>?_⟩
    let a₀:J:=(x,p a x)
    let a₁:J:=(y,p a y)
    have h:‖a₀-a₁‖≤(2+3*C)*‖x-y‖^α:=by
      have pD:=actualGraph_same_outer_slope_Holder_in_Euclidean_norm U (p a) α C (pJet a) x hx y hy
      exact (c30rTod5_pair_norm_le_sum x y _ _).trans ((add_le_add (little x hx y hy) pD).trans_eq (by ring))
    change |g a₀-g a₁|≤_
    rw [←Real.norm_eq_abs]
    change ‖((fderiv ℝ (F a i) a₀)-(fderiv ℝ (F a i) a₁)) w‖≤_
    refine ((fderiv ℝ (F a i) a₀-fderiv ℝ (F a i) a₁).le_opNorm w).trans ?_
    exact (mul_le_mul_of_nonneg_right (Dlip a i a₀ a₁ (room a x (buf hx)) (room a y (buf hy))) (norm_nonneg _)).trans
      ((mul_le_of_le_one_right (by positivity) w1).trans
        ((mul_le_mul_of_nonneg_left h b0).trans (by
          rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left b0) (Real.rpow_nonneg (norm_nonneg _) _))))
  have axis(i:Ix3):‖endUnitAxis i‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have HA(a:I)(i j:Ix3):ActualGraphLocalScalarHolderBound U α D (fun y=>A a y i j):=
    angle a i (0,endUnitAxis j) (by change max ‖(0:V)‖ ‖endUnitAxis j‖≤1;rw [norm_zero,axis];norm_num)
  have HB(a:I)(i:Ix3):ActualGraphLocalScalarHolderBound U α D
      (fun y=>fderiv ℝ (F a i) (y,p a y) (endUnitAxis i,0)):=
    angle a i (endUnitAxis i,0) (by change max ‖endUnitAxis i‖ ‖(0:V)‖≤1;rw [norm_zero,axis];norm_num)
  have Hf(a:I):ActualGraphLocalScalarHolderBound U α (3*D) (f a):=by
    refine ⟨fun y hy=>?_,fun x hx y hy=>?_⟩
    · change |-(∑i:Ix3,fderiv ℝ (F a i) (y,p a y) (endUnitAxis i,0))|≤_
      rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑_i:Ix3,D := Finset.sum_le_sum (fun i _=>(HB a i).1 y hy)
        _ = _ := by simp
    · change |-(∑i:Ix3,fderiv ℝ (F a i) (x,p a x) (endUnitAxis i,0))-
          (-(∑i:Ix3,fderiv ℝ (F a i) (y,p a y) (endUnitAxis i,0)))|≤_
      rw [neg_sub_neg,abs_sub_comm,←Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑_i:Ix3,D*‖x-y‖^α:=Finset.sum_le_sum (fun i _=>(HB a i).2 x hx y hy)
        _ = _ := by simp;ring
  have equation(a:I)(y:V)(hy:y∈U):
      actualNewtonMatrixContraction (A a) (graphCoreHessian (u a)) y=f a y:=by
    have reg:ContDiffAt ℝ 2 (u a) y:=(us a).contDiffAt (isOpen_ball.mem_nhds (buf hy))
    have d₁:=reg.differentiableAt (by norm_num)
    have d₂:= (reg.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
    have row(i:Ix3):=actualGraph_outer_actual_stationary_flux_true_classical_chain (F a) (u a) y i
      (((fs a i).contDiffAt (Oo.mem_nhds (room a y (buf hy)))).differentiableAt (by norm_num)) d₁ d₂
    have E:=law a y (buf hy)
    simp_rw [row,Finset.sum_add_distrib] at E
    change actualGraphOuterFixedXFluxDivergence (F a) (y,p a y)+
      actualNewtonMatrixContraction (A a) (graphCoreHessian (u a)) y=0 at E
    change actualNewtonMatrixContraction (A a) (graphCoreHessian (u a)) y=
      -actualGraphOuterFixedXFluxDivergence (F a) (y,p a y)
    linarith only [E]
  obtain ⟨T,T0,bound⟩:=actualGraph_true_interior_uniform_Hessian α ell D ap a1 ep D0
  refine ⟨64*T*(B+3*D),by positivity,fun a i j=>?_⟩
  have P:=bound 0 R (by norm_num [R]) (by norm_num [R]) (u a) (f a) (A a) B (3*D) B0 (by positivity)
    ((us a).mono (ball_subset_ball (by norm_num [R]))) (fun x hx=>ub a x (buf hx))
    (Hf a) (HA a) (fun x hx=>sym a _ (room a x (buf hx)))
    (fun x hx v=>by
      have Rq:spinPhysicalQuadratic (A a x) (fun i=>v i)=
          ∑i:Ix3,(∑j:Ix3,fderiv ℝ (F a i) (x,p a x) (0,endUnitAxis j)*v j)*v i:=by
        unfold spinPhysicalQuadratic
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
          change fderiv ℝ (F a i) (x,p a x) (0,endUnitAxis j)*v i*v j=
            fderiv ℝ (F a i) (x,p a x) (0,endUnitAxis j)*v j*v i
          ring))
      rw [Rq]
      exact ellip a _ (room a x (buf hx)) v) (equation a) 0 (mem_ball_self (by norm_num [R])) i j
  norm_num only [R] at P
  norm_num [one_div] at P
  linarith only [P]

#print axioms c30rTod5_the_same_rescaled_stationary_pressure_and_bounded_classical_graphs_pay_one_true_central_hessian
end
end EMClassification.Tod4

