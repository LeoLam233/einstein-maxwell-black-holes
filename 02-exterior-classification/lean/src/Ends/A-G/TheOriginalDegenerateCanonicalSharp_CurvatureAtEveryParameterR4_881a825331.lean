import C30RSeatEndsTheSameStationaryErnstTripleAndTrueSolenoidalDensityForceBothWeightedDivergencesOfTheTransformedExtremeScreenToVanishOnEachPhysicalAngularBall
import C30RSeatEndsTheRankOneExtremeModelOfTheActualSharpErnstFamilyHasItsOwnTrueAreaAndExactHorizontalUnitNormalFluxInOneOriginalAngularRoom
import C30RSeatEndsTheSingleOriginalExtremeGaussianScreenPaysItsPhysicalAreaPositivityAndSymmetryOnEveryGenuineLaunchAngularBallR2
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

/-- On the genuine positive angular ball of the same original Gaussian writer, both the sharp surface divergence and the actual spacetime volume divergence of the metric-unit horizontal normal vanish. -/
theorem the_actual_degenerate_Ernst_model_has_divergence_free_physical_angular_drift_in_its_own_sharp_screen_and_zero_true_mean_curvature_on_every_horizontal_section
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀x,P (0,x)=x)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(fs:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
 (init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (read:∀i x:C,x∈(chartAt Ω i).source→chartAt Ω i x∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) x (W x)=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) (chartAt Ω i x))
 (comm:∀s t x,Φ (P (s,x),t)=P (s,Φ (x,t)))(inv:∀t x,Γ (Φ (x,t))=Γ x)
 (iso:∀t x u v,actualOriginalChargedTangentGram A (Φ (x,t)) (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedTangentGram A x u v)
 (pot:C→Ω₃)(pS:ContMDiff PC 𝓘(ℝ,Ω₃) ∞ pot)(pI:∀t x,pot (Φ (x,t))=pot x)
 (s:ℝ)(hs:s∈Icc (0:ℝ) 1)(i:C)(z:Ω)(live:z∈Metric.ball (chartAt Ω i i) (A i).d)
 (r:ℝ)(rp:0<r):
 let e:=chartAt Ω i
 let X:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>P (t,x)) 0 (1:ℝ)
 let q:=fun x:C=>actualOriginalChargedTangentGram A x (X x) (X x)
 let Hs:=fun x:C=>actualExtremeSharpCanonicalAngularWeight s (q x) (pot x).1 (pot x).2.1 (pot x).2.2
 let Γs:=fun y:Ω=>Hs (e.symm y)*Γ (e.symm y)
 let coef:=(1-s)/(1+s)
 let Y:=fun y:Ω=>fderiv ℝ (fun v:ℝ×Ω=>e (P (v.1,e.symm v.2))) (0,y) (1,0)
 let g:=fun y:Ω=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let G:=fun y=>Hs (e.symm y) • c30rTod5NativeSharpEndScreen (g y) (Y y) coef
 let D:=fun y=>Real.sqrt (originalSharpAngularGramDet (G y))
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let N:=fun x y=>originalExtremeModelHorizontalNormalDensity (G y) (Γs y) x (D y) (w y)
 let sw:=fun k:Fin 2=>fun y=>D y*(![(w y).1,(w y).2]:Fin 2→ℝ) k
 let J:=fun k:Fin 2=>fun y=>(![(N r y).2.1,(N r y).2.2]:Fin 2→ℝ) k
 0<Γs z*D z ∧
 (∑k:Fin 2,fderiv ℝ (sw k) z (trueChargedAngularBasis k))/D z=0 ∧
 (deriv (fun x=>(N x z).1) r+∑k:Fin 2,fderiv ℝ (J k) z (trueChargedAngularBasis k))/(Γs z*D z)=0:=by
 intro e X q Hs Γs l Y g G D w N sw J
 let d:=fun y:Ω=>actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (chargedGaussianAngleInjection y)
 let a:=fun x:C=>Hs x/(1+l*q x)
 let n:=fun x:C=>Real.sqrt (Hs x*Γ x)*a x
 let F:=trueNativeGenuineHorizonAngularMassFlux (A i).A (Γ∘e.symm)
 let ball:=Metric.ball (e i) (A i).d
 have raw(y:Ω)(hy:y∈ball):0<Hs (e.symm y) ∧ 0<1+l*q (e.symm y) ∧
   (∑k:Fin 2,fderiv ℝ (fun v=>a (e.symm v)*F k v) y (trueChargedAngularBasis k))=0 ∧
   (∑k:Fin 2,fderiv ℝ (fun v=>n (e.symm v)*F k v) y (trueChargedAngularBasis k))=0:=
   the_same_stationary_physical_Ernst_trace_makes_the_actual_canonical_area_ratio_and_its_horizontal_unit_normal_weight_preserve_the_true_angular_mass_current A owns Γ gs gp pde P ps p0 W Φ fs init curve read comm inv iso pot pS pI s hs i y hy
 have hl:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 have physical(y:Ω)(hy:y∈ball)(x:ℝ)(xp:0<x):
   0<D y ∧ D y=a (e.symm y)*d y ∧ N x y=(0,-(n (e.symm y)) • (d y • w y)):=by
   obtain ⟨sym,pos,area⟩:=the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) (owns i).1 y hy
   change Real.sqrt (originalSharpAngularGramDet (g y))=d y at area
   have normRead:q (e.symm y)=g y (Y y) (Y y):=Filter.Eventually.self_of_nhds (x:=y) (p:=fun z:Ω=>q (e.symm z)=g z (Y z) (Y z)) ((the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame A owns Γ gs gp pde P ps p0 i y hy).1)
   have h:0<Hs (e.symm y):=(raw y hy).1
   have e₀:=the_actual_horizontal_future_unit_normal_and_area_of_the_Ernst_rank_one_extreme_metric_give_precisely_the_weighted_original_angular_current_and_zero_radial_flux (g y) (Y y) (w y) sym pos l (Hs (e.symm y)) (Γ (e.symm y)) x hl h (gp _) xp
   have rast:D y=a (e.symm y)*d y:=by
     change Real.sqrt (originalSharpAngularGramDet (G y))=Hs (e.symm y)/(1+l*q (e.symm y))*d y
     rw [normRead,←area];exact e₀.1
   have da:0<d y:=by rw [←area];exact Real.sqrt_pos.mpr (the_actual_Ernst_rank_one_angular_screen_has_its_exact_two_dimensional_determinant_and_its_own_area_density_in_the_same_real_frame (g y) (Y y) sym pos l (Hs (e.symm y)) hl h).2.1
   refine ⟨by rw [rast];exact mul_pos (div_pos h (raw y hy).2.1) da,rast,?_⟩
   change originalExtremeModelHorizontalNormalDensity (G y) (Γs y) x (D y) (w y)=(0,-(Real.sqrt (Hs (e.symm y)*Γ (e.symm y))*(Hs (e.symm y)/(1+l*q (e.symm y)))) • (d y • w y))
   rw [normRead,←area];exact e₀.2.2
 have ff(k:Fin 2)(y:Ω):F k y=d y*(![(w y).1,(w y).2]:Fin 2→ℝ) k:=rfl
 have U:ball∈𝓝 z:=Metric.isOpen_ball.mem_nhds live
 have Df(k:Fin 2):sw k=ᶠ[𝓝 z] fun y=>a (e.symm y)*F k y:=by
   filter_upwards [U] with y hy
   change D y*_=_
   rw [(physical y hy r rp).2.1,ff,mul_assoc]
 have Nf(k:Fin 2):J k=ᶠ[𝓝 z] fun y=> -(n (e.symm y)*F k y):=by
   filter_upwards [U] with y hy
   change (![(N r y).2.1,(N r y).2.2]:Fin 2→ℝ) k=_
   rw [(physical y hy r rp).2.2,ff]
   fin_cases k <;>simp [smul_eq_mul] <;>ring
 have radial:(fun x=>(N x z).1)=ᶠ[𝓝 r] fun _=>0:=by
   filter_upwards [isOpen_Ioi.mem_nhds rp] with x hx;exact congrArg Prod.fst (physical z live x hx).2.2
 have d0:deriv (fun x=>(N x z).1) r=0:=((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq radial).deriv
 have dr:(∑k:Fin 2,fderiv ℝ (sw k) z (trueChargedAngularBasis k))=0:=by
   calc
     _=∑k:Fin 2,fderiv ℝ (fun y=>a (e.symm y)*F k y) z (trueChargedAngularBasis k):=by
       apply Finset.sum_congr rfl;intro k hk;rw [(Df k).fderiv_eq]
     _=0:=(raw z live).2.2.1
 have dn:(∑k:Fin 2,fderiv ℝ (J k) z (trueChargedAngularBasis k))=0:=by
   calc
     _=∑k:Fin 2,-fderiv ℝ (fun y=>n (e.symm y)*F k y) z (trueChargedAngularBasis k):=by
       apply Finset.sum_congr rfl;intro k hk;rw [(Nf k).fderiv_eq]
       simp only [fderiv_fun_neg,ContinuousLinearMap.neg_apply]
     _=0:=by rw [Finset.sum_neg_distrib,(raw z live).2.2.2,neg_zero]
 exact ⟨mul_pos (mul_pos (raw z live).1 (gp _)) (physical z live r rp).1,by rw [dr,zero_div],by rw [d0,dn,add_zero,zero_div]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_degenerate_Ernst_model_has_divergence_free_physical_angular_drift_in_its_own_sharp_screen_and_zero_true_mean_curvature_on_every_horizontal_section
