import C30RSeatEndsTheOriginalDegenerateCanonicalSharpScreenHasZeroGenuineAngularDivergenceAndItsPhysicalStationaryHorizontalSectionsHaveZeroMeanCurvatureAtEveryParameterR4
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

private theorem derivative_of_the_same_orbit_constant_in_the_barrier_chart
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(u:C→ℝ)
 (init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (same:∀t x,u (Φ (x,t))=u x)
 (i:C)(y:Ω)(tar:y∈(chartAt Ω i).target)(du:DifferentiableAt ℝ (u∘(chartAt Ω i).symm) y):
 let e:=chartAt Ω i
 let x:=e.symm y
 fderiv ℝ (u∘e.symm) y (mfderiv PC PC e x (W x))=0:=by
 intro e x
 let c:=fun t:ℝ=>Φ (x,t)
 have x0:c 0=x:=init x
 have dx:(c 0)∈e.source:=x0 ▸ e.map_target tar
 have ec:ContMDiffAt PC PC ∞ e (c 0):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds dx)
 have es:=(ec.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (curve x 0)
 have ed:HasDerivAt (e∘c) (mfderiv PC PC e (c 0) (((1:ℝ→L[ℝ]ℝ).smulRight (W (c 0))) 1)) 0:=(hasMFDerivAt_iff_hasFDerivAt.mp es).hasDerivAt
 change HasDerivAt (e∘c) (mfderiv PC PC e (c 0) ((1:ℝ) • W (c 0))) 0 at ed
 rw [one_smul,x0] at ed
 have at0:(e∘c) 0=y:=by change e (c 0)=_;rw [x0,e.right_inv tar]
 have hit:y=(e∘c) 0:=at0.symm
 have od:=HasFDerivAt.comp_hasDerivAt_of_eq (l:=u∘e.symm) (l':=fderiv ℝ (u∘e.symm) y) (f:=e∘c) (f':=mfderiv PC PC e x (W x)) 0 du.hasFDerivAt ed hit
 have nearby:∀ᶠ t:ℝ in 𝓝 0,c t∈e.source:=(curve x 0).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds dx)
 have equals:(u∘e.symm)∘(e∘c)=ᶠ[𝓝 0] fun _=>u x:=by
   filter_upwards [nearby] with t ht
   change u (e.symm (e (c t)))=u x
   rw [e.left_inv ht];exact same t x
 exact od.unique ((hasDerivAt_const (0:ℝ) (u x)).congr_of_eventuallyEq equals)

theorem the_actual_canonical_dilaton_and_its_own_extreme_screen_area_and_drift_satisfy_every_physical_density_derivative_needed_by_the_original_power_barrier_at_each_positive_launch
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
 (s:ℝ)(hs:s∈Icc (0:ℝ) 1)(i:C)(z:Ω)(live:z∈Metric.ball (chartAt Ω i i) (A i).d):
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
 0<Γs z ∧ 0<D z ∧ DifferentiableAt ℝ Γs z ∧ DifferentiableAt ℝ D z ∧ DifferentiableAt ℝ w z ∧
 fderiv ℝ Γs z (w z)=0 ∧ c30rTod5ActualPlaneVectorDivergence (fun y=>D y • w y) z=0:=by
 intro e X q Hs Γs l Y g G D w
 let d:=fun y:Ω=>Real.sqrt (originalSharpAngularGramDet (g y))
 let a:=fun x:C=>Hs x/(1+l*q x)
 let O:=Metric.ball (e i) (A i).d
 have hl:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 have tarif(y:Ω)(hy:y∈O):y∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have localData(y:Ω)(hy:y∈O):0<Hs (e.symm y)∧0<1+l*q (e.symm y)∧0<d y∧D y=a (e.symm y)*d y:=by
   obtain ⟨sy,po,_⟩:=the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) (owns i).1 y hy
   have raw:=the_same_stationary_physical_Ernst_trace_makes_the_actual_canonical_area_ratio_and_its_horizontal_unit_normal_weight_preserve_the_true_angular_mass_current A owns Γ gs gp pde P ps p0 W Φ fs init curve read comm inv iso pot pS pI s hs i y hy
   have nr:q (e.symm y)=g y (Y y) (Y y):=Filter.Eventually.self_of_nhds (x:=y) (p:=fun z:Ω=>q (e.symm z)=g z (Y z) (Y z)) ((the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame A owns Γ gs gp pde P ps p0 i y hy).1)
   have area:=the_actual_Ernst_rank_one_angular_screen_has_its_exact_two_dimensional_determinant_and_its_own_area_density_in_the_same_real_frame (g y) (Y y) sy po l (Hs (e.symm y)) hl raw.1
   refine ⟨raw.1,raw.2.1,Real.sqrt_pos.mpr area.2.1,?_⟩
   dsimp only [D,G,a,d];rw [nr];exact area.2.2.2
 have data:=localData z live
 have near:O∈𝓝 z:=Metric.isOpen_ball.mem_nhds live
 have rr:=the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame A owns Γ gs gp pde P ps p0 i z live
 have nat:ContMDiffAt PC PC ∞ e.symm z:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds (tarif z live))
 have pot':ContDiffAt ℝ ∞ (pot∘e.symm) z:=contMDiffAt_iff_contDiffAt.mp (pS.contMDiffAt.comp z nat)
 have gg:ContDiffAt ℝ ∞ (Γ∘e.symm) z:=contMDiffAt_iff_contDiffAt.mp (gs.contMDiffAt.comp z nat)
 have regular:=the_same_nonnegative_stationary_norm_and_original_three_angular_Ernst_fields_give_smooth_positive_true_area_and_horizontal_slice_density_multipliers
    s hs (q∘e.symm) (fun y=>(pot (e.symm y)).1) (fun y=>(pot (e.symm y)).2.1) (fun y=>(pot (e.symm y)).2.2) (Γ∘e.symm) z rr.2.2 (gp _) rr.2.1 pot'.fst pot'.snd.fst pot'.snd.snd gg
 have aS:ContDiffAt ℝ ∞ (a∘e.symm) z:=regular.2.2.2.1
 let den:=fun x:Ω=>1+l*q (e.symm x)
 have ds:ContDiffAt ℝ ∞ den z:=contDiffAt_const.add (contDiffAt_const.mul rr.2.1)
 have hS:ContDiffAt ℝ ∞ (Hs∘e.symm) z:= by
   apply (aS.mul ds).congr_of_eventuallyEq
   filter_upwards [near] with x hx
   exact (div_mul_cancel₀ (Hs (e.symm x)) (localData x hx).2.1.ne').symm
 have ΓD:DifferentiableAt ℝ Γs z:=(hS.mul gg).differentiableAt (by simp)
 have geom:=each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i z live
 have gr:ContDiffAt ℝ ∞ g z:=geom.1
 have wr:DifferentiableAt ℝ w z:=geom.2.1.differentiableAt (by simp)
 have gc(v u:Ω):ContDiffAt ℝ ∞ (fun x=>g x v u) z:=(gr.clm_apply contDiffAt_const).clm_apply contDiffAt_const
 have od:DifferentiableAt ℝ d z:=by
   have pos':0<originalSharpAngularGramDet (g z):=Real.sqrt_pos.mp data.2.2.1
   change DifferentiableAt ℝ (fun y=>Real.sqrt (g y (1,0) (1,0)*g y (0,1) (0,1)-(g y (1,0) (0,1))^2)) z
   exact ((((gc (1,0) (1,0)).mul (gc (0,1) (0,1))).sub ((gc (1,0) (0,1)).pow 2)).differentiableAt (by simp)).sqrt pos'.ne'
 have dens:DifferentiableAt ℝ D z:=by
   apply ((aS.differentiableAt (by simp)).mul od).congr_of_eventuallyEq
   filter_upwards [near] with x hx
   exact (localData x hx).2.2.2
 have posd:0<D z:=by rw [data.2.2.2];exact mul_pos (div_pos data.1 data.2.1) data.2.2.1
 have invari:=the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen P Φ (actualOriginalChargedTangentGram A) ps fs p0 comm iso Γ pot inv pI
 have bound(t:ℝ)(x:C):Hs (Φ (x,t))*Γ (Φ (x,t))=Hs x*Γ x:=(invari.2.2 s t x).2.1
 have dir:=derivative_of_the_same_orbit_constant_in_the_barrier_chart W Φ (fun x:C=>Hs x*Γ x) init curve bound i z (tarif z live) ΓD
 have vv:=read i (e.symm z) (e.map_target (tarif z live)) ((e.right_inv (tarif z live)).symm ▸ live)
 change mfderiv PC PC e (e.symm z) (W (e.symm z))=w (e (e.symm z)) at vv
 rw [e.right_inv (tarif z live)] at vv
 change fderiv ℝ Γs z (mfderiv PC PC e (e.symm z) (W (e.symm z)))=0 at dir
 have zeroAlong : fderiv ℝ Γs z (w z)=0:=
   (congrArg (fun v:Ω=> fderiv ℝ Γs z v) vv).symm.trans dir
 have hv:=the_actual_degenerate_Ernst_model_has_divergence_free_physical_angular_drift_in_its_own_sharp_screen_and_zero_true_mean_curvature_on_every_horizontal_section A owns Γ gs gp pde P ps p0 W Φ fs init curve read comm inv iso pot pS pI s hs i z live 1 zero_lt_one
 let V:=fun y:Ω=>D y • w y
 have vs:DifferentiableAt ℝ V z:=dens.smul wr
 have one:= (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z vs.hasFDerivAt
 have two:= (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z vs.hasFDerivAt
 have ex:((fderiv ℝ V z) (1,0)).1 + ((fderiv ℝ V z) (0,1)).2=
    ∑k:Fin 2,fderiv ℝ (fun y=>D y*(![(w y).1,(w y).2]:Fin 2→ℝ) k) z (trueChargedAngularBasis k):=by
   simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
   have eq1:(fun y=>D y*(w y).1)=(ContinuousLinearMap.fst ℝ ℝ ℝ)∘V:=rfl
   have eq2:(fun y=>D y*(w y).2)=(ContinuousLinearMap.snd ℝ ℝ ℝ)∘V:=rfl
   rw [eq1,eq2,one.fderiv,two.fderiv];rfl
 refine ⟨mul_pos data.1 (gp _),posd,ΓD,dens,wr,zeroAlong,?_⟩
 change ((fderiv ℝ V z) (1,0)).1 + ((fderiv ℝ V z) (0,1)).2=0
 rw [ex]
 exact (div_eq_zero_iff.mp hv.2.1).resolve_right posd.ne'
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_canonical_dilaton_and_its_own_extreme_screen_area_and_drift_satisfy_every_physical_density_derivative_needed_by_the_original_power_barrier_at_each_positive_launch
