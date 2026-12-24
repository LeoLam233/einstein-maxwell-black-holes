import C30RSeatEndsTheActualAngularRatioBlowupOfANondegeneratePhysicalEndHasExactlyItsOriginalStaticPowerGraphDivergenceWithoutChargingAnyReceivingAngleDerivativeR6
import C30RSeatEndsTheActualTemporalComparisonMetricAutomaticallyGivesAUniformSmallSignedPowerSlopeRangeAndACompactAdmissibleJetChamberForTheOriginalGraphOverEveryStationaryTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "B" => (ℝ×Y)
local notation "M₄" => (Matrix Ix4 Ix4 ℝ)

private theorem actual_Rindler_radial_weight (Γ k:ℝ)(γ:Matrix (Fin 2) (Fin 2) ℝ):
  c30rTod5RindlerStationaryPhysicalMatrix Γ k γ 0 1 1=Γ:=by
  simp [c30rTod5RindlerStationaryPhysicalMatrix,c30rTod5RindlerStationaryShear,
    c30rTod5RindlerStationaryDiagonal,Matrix.mul_apply,Fin.sum_univ_four]

/-- A compact family of actual Rindler normal and screen coefficients needs
no angular derivative price in the model divergence.  All times, both
slopes, and all parameters share one compact pressure-admissible jet body. -/
theorem one_compact_family_of_actual_nondegenerate_compensated_end_models_owns_both_true_power_graph_curvature_margins_and_its_admissible_physical_first_jet_body
 {P:Type*}[NormedAddCommGroup P][NormedSpace ℝ P]
 (S:Set P)(K O:Set B)(sc:IsCompact S)(kc:IsCompact K)(op:IsOpen O)(incl:K⊆O)
 (κ b p:ℝ)(kp:0<κ)(bp:0<b)(pp:0<p)(pl:p<1)(band:∀x∈K,x.1∈Icc (1/2:ℝ) 2)
 (A:P×B→M₄)(Γ:P→Y→ℝ)(γ:P→Y→Matrix (Fin 2) (Fin 2) ℝ)
 (sm:∀s∈S,∀x∈K,ContDiffAt ℝ ∞ A (s,x))
 (read:∀s∈S,∀x∈O,A (s,x)=c30rTod5RindlerStationaryPhysicalMatrix (Γ s x.2) (κ*x.1) (γ s x.2) 0)
 (live:∀s∈S,∀x∈O,0<Γ s x.2 ∧ 0<(γ s x.2).det ∧ 0<x.1)
 (sy:∀s∈S,∀x∈K,(A (s,x)).transpose=A (s,x)):
 let π:E→L[ℝ]B:=(axisRead 1).prod ((axisRead 2).prod (axisRead 3))
 let G:=fun (s:P)(w:E)=>A (s,π w)
 let q:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p a (w 1) else 0
 ∃a₀>0,∃c>0,∃J:Set C30RTod5BarrierFirstJet,IsCompact J ∧ J⊆c30rTod5BarrierFirstJetDomain ∧
  ∀s∈S,∀z:E,π z∈K→∀a∈Icc (0:ℝ) a₀,
  (G s z).transpose=G s z ∧ DifferentiableAt ℝ (G s) z ∧
  (∀h∈Icc (-a) a,DifferentiableAt ℝ (q h) z ∧ c30rTod5NativeBarrierFirstJetOf (G s) (q h) z∈J) ∧
  chartVectorDivergence (G s) (stationaryGraphNormalCoord (G s) (q a)) z≤ -c*a ∧
  c*a≤chartVectorDivergence (G s) (stationaryGraphNormalCoord (G s) (q (-a))) z:=by
 intro π G q
 let f:=fun (v:ℝ×B)(i:Ix3)=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p v.1 v.2.1 else 0
 have fd (a:ℝ)(x:B)(hh:x∈K):ContDiffAt ℝ ∞ f (a,x):=by
   apply contDiffAt_pi.mpr;intro i
   by_cases h:i=0
   · simp only [f,if_pos h,c30rTod5ActualNondegenerateScaledPowerSlope]
     have t:ContDiffAt ℝ ∞ (fun v:ℝ×B=>v.2.1) (a,x):=by fun_prop
     exact (contDiffAt_const.mul contDiffAt_fst).neg.mul ((Real.contDiffAt_rpow_const_of_ne (p:=p-1) (lt_of_lt_of_le (by norm_num) (band x hh).1).ne').comp (f:=fun v:ℝ×B=>v.2.1) (a,x) t)
   · simp only [f,if_neg h];exact contDiffAt_const
 have sat(s:P)(ss:s∈S)(x:B)(xx:x∈K):(A (s,x)).det<0 ∧ ((A (s,x))⁻¹) 0 0<0:=by
   obtain ⟨l,d,r⟩:=live s ss x (incl xx)
   obtain ⟨dt,_,inv,_⟩:=c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns (Γ s x.2) (κ*x.1) (γ s x.2) 0 l (mul_pos kp r) d
   rw [read s ss x (incl xx),dt,inv 0]
   exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (by positivity))) d,by change (-1:ℝ)/(_*_^2)<0;exact div_neg_of_neg_of_pos (by norm_num) (mul_pos l (sq_pos_of_pos (mul_pos kp r)))⟩
 obtain ⟨d,dp,J,jc,jo,jets⟩:=every_actual_parameter_dependent_temporal_metric_and_a_true_smooth_signed_radial_slope_vanishing_at_zero_have_one_compact_admissible_barrier_jet_body_uniform_in_all_stationary_time S K sc kc π A f sm sat fd (fun x _=>by funext i;simp [f,c30rTod5ActualNondegenerateScaledPowerSlope])
 let B₁:=fun u:P×B=>A u 1 1
 have cont:ContinuousOn B₁ (S×ˢK):=fun u hu=>(continuousAt_pi.mp (continuousAt_pi.mp (sm _ hu.1 _ hu.2).continuousAt 1) 1).continuousWithinAt
 obtain ⟨bound,hbound⟩:=(sc.prod kc).exists_bound_of_continuousOn cont
 let Γmax:=max 1 bound
 have mp:0<Γmax:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 let depth:=min d (1/(4*(κ*b*p+1)))
 have depthP:0<depth:=lt_min dp (by positivity)
 let c:=κ*b*p*(p+1)/(4*Real.sqrt Γmax)
 refine ⟨depth,depthP,c,by dsimp only [c];positivity,J,jc,jo,?_⟩
 intro s ss z zz a aa
 let x:=π z
 have xK:x∈K:=zz
 have X:x∈O:=incl xK
 obtain ⟨l,det,r⟩:=live s ss x X
 have ts:ContDiffAt ℝ ∞ (G s) z:=(sm s ss x xK).comp (f:=fun w:E=>(s,π w)) z (contDiffAt_const.prodMk π.contDiff.contDiffAt)
 have fg:DifferentiableAt ℝ (G s) z:=ts.differentiableAt (by simp)
 have sym:(G s z).transpose=G s z:=sy s ss x xK
 have dn:(G s z).det<0:=(sat s ss x xK).1
 have mi:MetricJetAt (fun w=>(G s w)⁻¹) z:=by
   intro i j
   let V:Set M₄:={m|m.det<0}
   have cs:ContDiff ℝ ∞ (fun m:M₄=>m.det):=contDiffOn_univ.mp (actualMatrix_det_contDiffOn (univ:Set M₄) id (fun i j=>by fun_prop))
   have vo:IsOpen V:=isOpen_lt cs.continuous continuous_const
   have ci:=actualMatrix_inverse_coefficient_contDiffOn V id (fun i j=>by fun_prop) (fun m hm=>(show m.det<0 from hm).ne) i j
   exact ((ci.contDiffAt (vo.mem_nhds dn)).differentiableAt (by simp)).comp z fg
 have md:MetricJetAt (G s) z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp fg i) j
 have trueΓ:Γ s x.2=B₁ (s,x):=by dsimp only [B₁];rw [read s ss x X,actual_Rindler_radial_weight]
 have bound':Γ s x.2≤Γmax:=by rw [trueΓ];exact (le_abs_self _).trans ((hbound (s,x) ⟨ss,xK⟩).trans (le_max_right _ _))
 obtain ⟨hc,pu,plow,upper,lower⟩:=c30rTod5_the_same_actual_nondegenerate_model_has_opposite_uniform_strict_power_barrier_margins (Γ s x.2) Γmax (Real.sqrt (γ s x.2).det) κ b p a x.1 l bound' (Real.sqrt_pos.mpr det) kp bp pp pl aa.1 (aa.2.trans (min_le_right _ _)) (band x xK)
 have hit(h:ℝ)(hh:0<1-κ^2*(x.1)^2*(c30rTod5ActualNondegenerateScaledPowerSlope b p h x.1)^2):
   chartVectorDivergence (G s) (stationaryGraphNormalCoord (G s) (q h)) z=
    deriv (c30rTod5ActualNondegenerateRadialDensityFlux (Γ s x.2) (Real.sqrt (γ s x.2).det) κ b p h) x.1/(Γ s x.2*κ*x.1*Real.sqrt (γ s x.2).det):=
   (the_positive_gravity_model_in_its_compensated_angular_ratio_room_has_its_actual_full_four_divergence_given_by_the_original_power_graph_radial_flux (G s) (π ⁻¹' O) (op.preimage π.continuous) z X (Γ s) (γ s) κ b p h kp (fun w hw=>read s ss (π w) hw) (fun w hw=>live s ss (π w) hw) md mi sym hh).2
 have register(h:ℝ)(hr:h∈Icc (-a) a):DifferentiableAt ℝ (q h) z ∧ c30rTod5NativeBarrierFirstJetOf (G s) (q h) z∈J:=by
   have ad:a≤d:=aa.2.trans (min_le_left _ _)
   have qs:ContDiffAt ℝ ∞ (q h) z:=(fd h x xK).comp (f:=fun w:E=>(h,π w)) z (contDiffAt_const.prodMk π.contDiff.contDiffAt)
   exact ⟨qs.differentiableAt (by simp),jets s ss h ⟨(neg_le_neg ad).trans hr.1,hr.2.trans ad⟩ z zz _ _ (Filter.Eventually.of_forall (fun _=>rfl))⟩
 exact ⟨sym,fg,register,(hit a ((by norm_num:(0:ℝ)<3/4).trans_le pu)).le.trans upper,lower.trans (hit (-a) ((by norm_num:(0:ℝ)<3/4).trans_le plow)).symm.le⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_compact_family_of_actual_nondegenerate_compensated_end_models_owns_both_true_power_graph_curvature_margins_and_its_admissible_physical_first_jet_body
