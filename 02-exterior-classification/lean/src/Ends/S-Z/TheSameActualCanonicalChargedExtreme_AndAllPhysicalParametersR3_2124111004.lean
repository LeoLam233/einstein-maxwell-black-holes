import C30RSeatEndsEachActualChargedExtremeErnstLimitPaysTheGenuineNativePressureAndBothPowerMeanCurvatureMarginsOnTheWholePositiveRatioShellWithItsOwnMovingAngularDriftR4
import C30RSeatEndsTheActualTemporalComparisonMetricAutomaticallyGivesAUniformSmallSignedPowerSlopeRangeAndACompactAdmissibleJetChamberForTheOriginalGraphOverEveryStationaryTimeR2
import C30RSeatEndsTheActualDeformedNormalFactorOfTheSameChargedScreenHasVanishingDriftDerivativeAndItsOwnPhysicalWeightedAngularDivergenceInTheExactPowerBarrierCoordinatesR2
import C30RSeatEndsTheExactFourDimensionalOriginalChargedBarrierMatrixAndItsOwnInverseHaveAllTheTrueSpatialAndTimeDerivativesOnTheSameNativePositiveAngularBallR3
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Matrix.Norms.Elementwise Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))


/-- At unit ratio the radial slot is exactly the true normal factor.  We
use its compact range, not a bound postulated for the charged screen. -/
private theorem radial_one (g:ℝ)(h:Matrix (Fin 2) (Fin 2) ℝ)(w v:Fin 2→ℝ):
    c30rTod5DegenerateStationaryPhysicalMatrix g 1 h w v 1 1=g:=by
  simp [c30rTod5DegenerateStationaryPhysicalMatrix,c30rTod5DegenerateStationaryShear,
    c30rTod5DegenerateStationaryDiagonal,actualGraphOneAxisBlock,Matrix.mul_apply,Fin.sum_univ_four]

/-- A single genuine Gaussian launch pays a compact admissible first-jet
body for both slopes and *uniform* strict curvature margins on the same
marked compact angular-ratio window; the parameter and all times are free. -/
theorem the_true_charged_extreme_launch_pays_one_compact_barrier_jet_body_and_both_physical_mean_curvature_margins_over_all_its_stationary_times_and_all_canonical_parameters
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P (orientedStationaryTime up v.1) v.2))(p0:∀x,P (orientedStationaryTime up 0) x=x)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(fs:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
 (init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (read:∀i x:C,x∈(chartAt Ω i).source→chartAt Ω i x∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) x (W x)=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) (chartAt Ω i x))
 (comm:∀s t x,Φ (P (orientedStationaryTime up s) x,t)=P (orientedStationaryTime up s) (Φ (x,t)))(inv:∀t x,Γ (Φ (x,t))=Γ x)
 (iso:∀t x u v,actualOriginalChargedTangentGram A (Φ (x,t)) (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedTangentGram A x u v)
 (pot:C→Ω₃)(pS:ContMDiff PC 𝓘(ℝ,Ω₃) ∞ pot)(pI:∀t x,pot (Φ (x,t))=pot x)

 (i:C)(K:Set (ℝ×Ω))(kc:IsCompact K)(kr:K⊆Icc (1/2:ℝ) 2 ×ˢMetric.ball (chartAt Ω i i) (A i).d)
 (p b:ℝ)(p₀:0<p)(p₁:p<1)(b₀:0<b):
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 let G:ℝ→Cov2:=fun s=>originalSharpExtremePhysicalLimit A Γ pot P up i s
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope b p a (w 1) else 0
 ∃d>0,∃c>0,∃J:Set C30RTod5BarrierFirstJet,IsCompact J ∧ J⊆c30rTod5BarrierFirstJetDomain ∧
 ∀s∈Icc (0:ℝ) 1,∀z:E,π z∈K→∀a∈Icc (0:ℝ) d,
    (G s z).transpose=G s z ∧ DifferentiableAt ℝ (G s) z ∧
    (∀h∈Icc (-a) a,DifferentiableAt ℝ (slope h) z ∧ c30rTod5NativeBarrierFirstJetOf (G s) (slope h) z∈J) ∧
    chartVectorDivergence (G s) (stationaryGraphNormalCoord (G s) (slope a)) z≤ -c*a ∧
    c*a≤chartVectorDivergence (G s) (stationaryGraphNormalCoord (G s) (slope (-a))) z:=by
 intro π G slope
 let U:=Metric.ball (chartAt Ω i i) (A i).d
 let z₀:=fun x:ℝ×Ω=>originalChargedNativePhaseVector (0,x.1,x.2)
 let g:ℝ×(ℝ×Ω)→Matrix Ix4 Ix4 ℝ:=fun x=>G x.1 (z₀ x.2)
 let f:=fun (x:ℝ×(ℝ×Ω))(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope b p x.1 x.2.1 else 0
 have geo(s r:ℝ)(y:Ω)(hs:s∈Icc (0:ℝ) 1)(hr:0<r)(hy:y∈U):
     ContDiffAt ℝ ∞ g (s,r,y) ∧ (g (s,r,y)).det<0 ∧ ((g (s,r,y))⁻¹) 0 0<0 ∧
     ∀a w,G a w=g (a,π w):=
   the_same_genuine_charged_gaussian_launch_gives_a_jointly_smooth_safe_Ernst_switch_matrix_at_every_physical_ratio_whose_four_dimensional_reader_is_independent_of_all_stationary_time A owns Γ gs gp pde P up ps p0 pot pS i s r y hr hs hy
 have pos(x:ℝ×Ω)(hx:x∈K):0<x.1:=lt_of_lt_of_le (by norm_num) (kr hx).1.1
 have fd(a:ℝ)(x:ℝ×Ω)(hx:x∈K):ContDiffAt ℝ ∞ f (a,x):=by
   apply contDiffAt_pi.mpr;intro k
   by_cases hk:k=0
   · simp only [f,if_pos hk,c30rTod5DegenerateScaledPowerSlope]
     have pr:ContDiffAt ℝ ∞ (fun y:ℝ×(ℝ×Ω)=>y.2.1) (a,x):=by fun_prop
     exact (contDiffAt_const.mul contDiffAt_fst).mul ((Real.contDiffAt_rpow_const_of_ne (p:=-p-1) (pos x hx).ne').comp (f:=fun y:ℝ×(ℝ×Ω)=>y.2.1) (a,x) pr)
   · simp only [f,if_neg hk];exact contDiffAt_const
 obtain ⟨d,dp,J,jc,jo,jets⟩:=every_actual_parameter_dependent_temporal_metric_and_a_true_smooth_signed_radial_slope_vanishing_at_zero_have_one_compact_admissible_barrier_jet_body_uniform_in_all_stationary_time
      (Icc (0:ℝ) 1) K isCompact_Icc kc π g f (fun s hs x hx=>(geo s x.1 x.2 hs (pos x hx) (kr hx).2).1)
      (fun s hs x hx=>⟨(geo s x.1 x.2 hs (pos x hx) (kr hx).2).2.1,(geo s x.1 x.2 hs (pos x hx) (kr hx).2).2.2.1⟩)
      fd (fun x hx=>by funext k;simp [f,c30rTod5DegenerateScaledPowerSlope])
 let T:=fun x:ℝ×(ℝ×Ω)=>g (x.1,1,x.2.2) 1 1
 have td:ContinuousOn T (Icc (0:ℝ) 1×ˢK):=by
   intro x hx
   have v:ContDiffAt ℝ ∞ (fun y:ℝ×(ℝ×Ω)=>(y.1,(1:ℝ),y.2.2)) x:=by fun_prop
   have v':ContDiffAt ℝ ∞ (g ∘ (fun y:ℝ×(ℝ×Ω)=>(y.1,(1:ℝ),y.2.2))) x:=(geo x.1 1 x.2.2 hx.1 zero_lt_one (kr hx.2).2).1.comp x v
   exact (continuousAt_pi.mp (continuousAt_pi.mp v'.continuousAt 1) 1).continuousWithinAt
 obtain ⟨B,hB⟩:=(isCompact_Icc.prod kc).exists_bound_of_continuousOn td
 let Γmax:=max 1 B
 have gmaxp:0<Γmax:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 let c:=b*p*(2-p)/(2*Real.sqrt Γmax)
 have cp:0<c:=div_pos (mul_pos (mul_pos b₀ p₀) (by linarith)) (mul_pos (by norm_num) (Real.sqrt_pos.mpr gmaxp))
 let a₀:=min d (1/(4*(b*p+1)))
 have ap:0<a₀:=lt_min dp (by positivity)
 refine ⟨a₀,ap,c,cp,J,jc,jo,?_⟩
 intro s ss z hz a ha
 have ge:=geo s (π z).1 (π z).2 ss (pos _ hz) (kr hz).2
 have sym:=(the_actual_charged_power_barrier_matrix_owns_its_metric_and_inverse_jets_on_the_whole_native_positive_ratio_room_and_uses_the_exact_physical_screen_area A owns Γ gs gp pde P up ps p0 pot pS i s ss z (pos _ hz) (kr hz).2).2.2.1
 have gd:DifferentiableAt ℝ (G s) z:=by
   have eq:G s=fun w:E=>g (s,π w):=funext (ge.2.2.2 s)
   rw [eq];exact (ge.1.comp (f:=fun w:E=>(s,π w)) z (contDiffAt_const.prodMk π.contDiff.contDiffAt)).differentiableAt (by simp)
 have register(h:ℝ)(hh:h∈Icc (-a) a):DifferentiableAt ℝ (slope h) z ∧ c30rTod5NativeBarrierFirstJetOf (G s) (slope h) z∈J:=by
   have bound:a≤d:=ha.2.trans (min_le_left _ _)
   have dv:ContDiffAt ℝ ∞ (slope h) z:=(fd h (π z) hz).comp (f:=fun w:E=>(h,π w)) z (contDiffAt_const.prodMk π.contDiff.contDiffAt)
   refine ⟨dv.differentiableAt (by simp),jets s ss h ⟨(neg_le_neg bound).trans hh.1,hh.2.trans bound⟩ z hz _ _ ?_⟩
   exact Filter.Eventually.of_forall (fun w=>Prod.ext (ge.2.2.2 s w) rfl)
 let e:=chartAt Ω i
 let Pt:=fun v:ℝ×C=>P (orientedStationaryTime up v.1) v.2
 let X:=fun t:C=>mfderiv RModel PC (fun a:ℝ=>Pt (a,t)) 0 (1:ℝ)
 let q:=fun t:C=>actualOriginalChargedTangentGram A t (X t) (X t)
 let y:=(π z).2
 let v:=pot (e.symm y)
 let L:=actualExtremeSharpCanonicalAngularWeight s (q (e.symm y)) v.1 v.2.1 v.2.2
 have yr:chargedGaussianAngleProjection (z₀ (1,y))=y:=by
   ext <;>simp [z₀,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 have xr:axisRead 1 (z₀ (1,y))=1:=by simp [z₀,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have actual:=the_same_genuine_charged_end_in_its_unchanged_receiving_chart_reads_exactly_its_canonical_curvature_barrier_model_at_every_time A Γ pot P up i s (z₀ (1,y))
 have hit:q (e.symm y) =
    let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
    let Y:=fderiv ℝ (fun v:ℝ×Ω=>e (Pt (v.1,e.symm v.2))) (0,y) (1,0)
    g Y Y:= Filter.Eventually.self_of_nhds (x:=y) (p:=fun t:Ω=>q (e.symm t)=
       (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection t))
       (fderiv ℝ (fun v:ℝ×Ω=>e (Pt (v.1,e.symm v.2))) (0,t) (1,0))
       (fderiv ℝ (fun v:ℝ×Ω=>e (Pt (v.1,e.symm v.2))) (0,t) (1,0)))
       (the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame A owns Γ gs gp pde Pt ps p0 i y (kr hz).2).1
 have exactΓ:T (s,π z)=L*Γ (e.symm y):=by
   change originalSharpExtremePhysicalLimit A Γ pot P up i s (z₀ (1,y)) 1 1=_
   rw [actual];dsimp only;rw [yr,xr,radial_one]
   dsimp only [L,v];rw [hit]
 have bound:L*Γ (e.symm y)≤Γmax:=by
   rw [←exactΓ];exact (le_abs_self _).trans ((hB (s,π z) ⟨ss,hz⟩).trans (le_max_right _ _))
 obtain ⟨_,_,_,hm,hp⟩:=every_actual_canonical_extreme_horizon_comparison_gives_the_true_positive_graph_pressure_and_opposite_mean_curvature_margins_on_the_same_whole_native_ratio_shell A owns Γ gs gp pde P up ps p0 W Φ fs init curve read comm inv iso pot pS pI s ss i z (kr hz).2 p b a Γmax p₀ p₁ b₀ ha.1 (ha.2.trans (min_le_right _ _)) (kr hz).1 bound
 exact ⟨sym,gd,register,hm,hp⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_charged_extreme_launch_pays_one_compact_barrier_jet_body_and_both_physical_mean_curvature_margins_over_all_its_stationary_times_and_all_canonical_parameters
