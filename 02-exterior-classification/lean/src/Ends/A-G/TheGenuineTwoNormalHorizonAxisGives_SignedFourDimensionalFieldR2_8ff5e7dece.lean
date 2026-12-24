import C30RSeatEndsTheActualCompactNondegenerateMovingAngularModelsOwnOneAdmissibleBarrierJetBodyAndBothStrictCurvatureMarginsForEveryCanonicalParameterAndTrueRatioR3
import C30RSeatEndsTheGenuineMovingAngularFootOfATwoRatioRindlerBlowupHasItsActualCanonicalStaticMatrixAndStrictTimeInverseUsingOnlyTheThreeOriginalTracesAndPositiveScreenR2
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

def actualRindlerAngularBlock (g:M₄):Matrix (Fin 2) (Fin 2) ℝ:=fun i j=>g i.succ.succ j.succ.succ

/-- The canonical parameters and the moving angular foot are read from
the actual signed four-field on the axis. This permits parameter end
values 0 and 1 without assuming a signed angular jet bound elsewhere. -/
theorem the_genuine_signed_axis_field_itself_pays_one_compact_pressure_chamber_and_both_full_nondegenerate_power_curvatures_for_the_moving_receiving_foot_on_every_unbounded_time_line
 (μ ν κ b p:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0<b)(pp:0<p)(pl:p<1)
 (K T:Set Y)(kc:IsCompact K)(op:IsOpen T)(kt:K⊆T)(g:ℝ→Y→M₄)
 (gs:∀s∈Icc (0:ℝ) 1,∀x∈T,ContDiffAt ℝ ∞ (fun z:ℝ×Y=>g z.1 z.2) (s,x))
 (axis:∀s∈Icc (0:ℝ) 1,∀x∈T,0<g s x 0 1 ∧ 0<(actualRindlerAngularBlock (g s x)).det ∧ (actualRindlerAngularBlock (g s x)).transpose=actualRindlerAngularBlock (g s x)):
 let foot:=fun (x:Y)(ε:ℝ)(w:E)=>x+ε • (axisRead 2 w,axisRead 3 w)
 let G:=fun (s:ℝ)(x:Y)(ε:ℝ)(w:E)=>
   let m:=g s (foot x ε w)
   c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*m 0 1) (κ*w 1) (actualRindlerAngularBlock m) 0
 let q:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p a (w 1) else 0
 ∃δ>0,∃a₀>0,∃c>0,∃J:Set C30RTod5BarrierFirstJet,IsCompact J ∧ J⊆c30rTod5BarrierFirstJetDomain ∧
 ∀s∈Icc (0:ℝ) 1,∀x∈K,∀ε∈Icc (0:ℝ) δ,∀w:E,w 1∈Icc (1/2:ℝ) 2→(w 2,w 3)=(0:Y)→∀a∈Icc (0:ℝ) a₀,
 (G s x ε w).transpose=G s x ε w ∧ DifferentiableAt ℝ (G s x ε) w ∧
 (∀h∈Icc (-a) a,DifferentiableAt ℝ (q h) w ∧ c30rTod5NativeBarrierFirstJetOf (G s x ε) (q h) w∈J) ∧
 chartVectorDivergence (G s x ε) (stationaryGraphNormalCoord (G s x ε) (q a)) w≤ -c*a ∧
 c*a≤chartVectorDivergence (G s x ε) (stationaryGraphNormalCoord (G s x ε) (q (-a))) w:=by
 intro foot G q
 obtain ⟨δ,dp,thick⟩:=kc.exists_cthickening_subset_open op kt
 let Λ:=(ℝ×Y×ℝ)
 let S':Set Λ:=Icc 0 1×ˢK×ˢIcc 0 δ
 let K':Set B:=Icc (1/2:ℝ) 2×ˢ({0}:Set Y)
 let O:Set B:=Ioi (0:ℝ)×ˢMetric.ball (0:Y) 1
 have incl:K'⊆O:=fun z h=>⟨lt_of_lt_of_le (by norm_num) h.1.1,by rw [Set.mem_singleton_iff.mp h.2];simp⟩
 let f:=fun v:Λ×B=>v.1.2.1+v.1.2.2 • v.2.2
 have inside(t:Λ)(ht:t∈S')(z:B)(hz:z∈O):f (t,z)∈T:=by
   apply thick
   apply Metric.mem_cthickening_of_dist_le _ t.2.1 _ K ht.2.1
   have uz:‖z.2‖≤1:=by simpa only [Metric.mem_ball,dist_zero_right] using (show dist z.2 0<1 from hz.2).le
   change dist (t.2.1+t.2.2 • z.2) t.2.1≤δ
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.2.2.1]
   exact (mul_le_mul_of_nonneg_left uz ht.2.2.1).trans (by simpa using ht.2.2.2)
 let H':=fun (t:Λ)(x:Y)=>2*μ*ν*(g t.1 (t.2.1+t.2.2 • x)) 0 1
 let γ:=fun (t:Λ)(x:Y)=>actualRindlerAngularBlock (g t.1 (t.2.1+t.2.2 • x))
 let A:=fun u:Λ×B=>c30rTod5RindlerStationaryPhysicalMatrix (H' u.1 u.2.2) (κ*u.2.1) (γ u.1 u.2.2) 0
 have geom(t:Λ)(ht:t∈S')(z:B)(hz:z∈O):0<H' t z.2 ∧ 0<(γ t z.2).det ∧ 0<z.1:=by
   obtain ⟨oo,dd,_⟩:=axis t.1 ht.1 _ (inside t ht z hz)
   exact ⟨mul_pos (mul_pos (mul_pos (by norm_num) mp) np) oo,dd,hz.1⟩
 have shake:c30rTod5RindlerStationaryShear 0=1:=by ext i j;fin_cases i <;>fin_cases j <;>rfl
 have form(t:Λ)(z:B):A (t,z)=c30rTod5RindlerStationaryDiagonal (H' t z.2) (κ*z.1) (γ t z.2):=by
   simp [A,c30rTod5RindlerStationaryPhysicalMatrix,shake]
 have sm(t:Λ)(ht:t∈S')(z:B)(hz:z∈K'):ContDiffAt ℝ ∞ A (t,z):=by
   let fg:=fun u:Λ×B=>g u.1.1 (f u)
   have fd:ContDiff ℝ ∞ (fun u:Λ×B=>(u.1.1,f u)):=by
     change ContDiff ℝ ∞ (fun u:(ℝ×Y×ℝ)×B=>(u.1.1,u.1.2.1+u.1.2.2 • u.2.2))
     fun_prop
   have gd:ContDiffAt ℝ ∞ fg (t,z):=(gs t.1 ht.1 _ (inside t ht z (incl hz))).comp (f:=fun u:Λ×B=>(u.1.1,f u)) (t,z) fd.contDiffAt
   have slot(k j:Ix4):ContDiffAt ℝ ∞ (fun u:Λ×B=>fg u k j) (t,z):=contDiffAt_pi.mp (contDiffAt_pi.mp gd k) j
   have g0:ContDiffAt ℝ ∞ (fun u:Λ×B=>H' u.1 u.2.2) (t,z):=contDiffAt_const.mul (slot 0 1)
   have kk:ContDiffAt ℝ ∞ (fun u:Λ×B=>(κ*u.2.1)^2) (t,z):=by fun_prop
   have loc:A=fun u:Λ×B=>c30rTod5RindlerStationaryDiagonal (H' u.1 u.2.2) (κ*u.2.1) (γ u.1 u.2.2):=funext fun u=>form u.1 u.2
   rw [loc]
   apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
   fin_cases i <;>fin_cases j <;> first | exact (g0.mul kk).neg | exact g0 | exact slot 2 2 | exact slot 2 3 | exact slot 3 2 | exact slot 3 3 | exact contDiffAt_const
 have sy(t:Λ)(ht:t∈S')(z:B)(hz:z∈K'):(A (t,z)).transpose=A (t,z):=by
   obtain ⟨_,_,sym⟩:=axis t.1 ht.1 _ (inside t ht z (incl hz))
   rw [form]
   ext i j;fin_cases i <;>fin_cases j <;>first | rfl | exact congrFun (congrFun sym 0) 1 | exact congrFun (congrFun sym 1) 0
 obtain ⟨a,ap,k,kk,J,jc,jo,shell⟩:=one_compact_family_of_actual_nondegenerate_compensated_end_models_owns_both_true_power_graph_curvature_margins_and_its_admissible_physical_first_jet_body S' K' O (isCompact_Icc.prod (kc.prod isCompact_Icc)) (isCompact_Icc.prod isCompact_singleton) (isOpen_Ioi.prod Metric.isOpen_ball) incl κ b p kp bp pp pl (fun _ h=>h.1) A H' γ sm (fun _ _ _ _=>rfl) geom sy
 refine ⟨δ,dp,a,ap,k,kk,J,jc,jo,?_⟩
 intro s ss x xx ε ee w ww wz amp ha
 exact shell (s,x,ε) ⟨ss,xx,ee⟩ w ⟨ww,Set.mem_singleton_iff.mpr wz⟩ amp ha
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_signed_axis_field_itself_pays_one_compact_pressure_chamber_and_both_full_nondegenerate_power_curvatures_for_the_moving_receiving_foot_on_every_unbounded_time_line
