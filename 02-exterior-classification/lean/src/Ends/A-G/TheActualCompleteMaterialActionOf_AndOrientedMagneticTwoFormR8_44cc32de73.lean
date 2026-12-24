import C30RSeatEndsEachGenuineChargedHorizonChartPaysTheFullOrientedMagneticTwoFormEquationAndSmoothElectricScalarForItsOwnSolenoidalMaterialDriftR6
import C30RSeatEndsTheGenuineElectricPotentialAndAngularFaradayTwoFormGlueAcrossAllTheOriginalGaussianRoomsWithTheirLiteralReceivedTangentDeterminants
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

theorem the_complete_genuine_material_drift_flow_of_the_charged_zero_gravity_end_preserves_its_actual_electric_scalar_and_material_faraday_two_form
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)):

 (∀t x,actualOriginalChargedElectricScalar A (Φ (x,t))=actualOriginalChargedElectricScalar A x) ∧
 ∀t x,∀u v:TangentSpace PC x,actualOriginalChargedMagneticForm A (Φ (x,t))
   (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedMagneticForm A x u v:=by
 classical
 constructor
 · intro t b
   let c:=fun s:ℝ=>Φ (b,s)
   let ψ:=actualOriginalChargedElectricScalar A
   have dz(s:ℝ):HasDerivAt (ψ ∘ c) 0 s:=by
     let x:=c s;let e:=chartAt Y x;let L:=chargedGaussianAngleInjection
     let f:=(A x).A.ψ ∘ L
     have sx:x∈e.source:=mem_chart_source Y x
     have bs:e x∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
     have smooth:ContMDiffAt PC PC ∞ e x:=(contMDiffOn_chart (I:=PC) (x:=x)).contMDiffAt (e.open_source.mem_nhds sx)
     have ee:=each_real_charged_gaussian_ball_has_the_electric_drift_equation_and_full_two_leg_oriented_magnetic_Killing_identity A owns Γ gs gp pde x (e x) bs
     have fj:ContMDiffAt PC RModel ∞ f (e x):=contMDiffAt_iff_contDiffAt.mpr ee.1.1
     have eq:ψ=ᶠ[𝓝 x]f ∘ e:=by
       filter_upwards [e.open_source.mem_nhds sx,(e.continuousAt sx).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds bs)] with y hs hb
       exact (each_genuine_original_charged_screen_chart_reads_one_global_electric_scalar_and_one_global_oriented_angular_faraday_form A x y hs hb 0 0).1
     have pψ:ContMDiffAt PC RModel ∞ ψ x:=(fj.comp x smooth).congr_of_eventuallyEq eq
     have compRead:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=RModel) (g:=f) (f:=(e:C→Y)) x (fj.mdifferentiableAt (by simp)) (smooth.mdifferentiableAt (by simp)) (W x)
     have dψ : mfderiv PC RModel ψ x (W x)=mfderiv PC RModel (f ∘ (e:C→Y)) x (W x):=DFunLike.congr_fun (eq.mfderiv_eq (I:=PC) (I':=RModel)) (W x)
     rw [read x x sx bs,mfderiv_eq_fderiv] at compRead
     have zero:mfderiv PC RModel ψ x (W x)=0:=dψ.trans (compRead.trans ee.1.2)
     have dj:=(pψ.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (ic b s)
     have hm:=(hasMFDerivAt_iff_hasFDerivAt.mp dj).hasDerivAt
     change HasDerivAt (ψ ∘ c) (mfderiv PC RModel ψ x ((1:ℝ) • W x)) s at hm
     rw [one_smul,zero] at hm
     exact hm
   have q:=is_const_of_deriv_eq_zero (fun s=>(dz s).differentiableAt) (fun s=>(dz s).deriv) t 0
   simpa only [Function.comp_apply,c,init] using q
 ·
  apply the_full_smooth_material_action_preserves_its_own_original_screen_on_all_tangent_legs_from_the_time_zero_Killing_identity_on_each_genuine_room Φ sm init grp (actualOriginalChargedMagneticForm A)
  intro x u v
  let e:=chartAt Y x;let p:ℝ×Y:=(0,e x);let B:=Metric.ball (e x) (A x).d
  let f:=fun (t:ℝ)(z:C)=>Φ (z,t)
  let z:=fun (q:ℝ×Y)=>f q.1 (e.symm q.2)
  let φ:=fun(q:ℝ×Y)=>e (z q)
  let V:=chargedNativePhysicalDriftVector (A x).A (Γ ∘ e.symm)
  let G:=originalChargedRoomMagneticArea (A x).A
  let du:=mfderiv PC PC e x u;let dv:=mfderiv PC PC e x v
  have xs:x∈e.source:=mem_chart_source _ x
  have et:e x∈e.target:=e.map_source xs
  have back:e.symm (e x)=x:=e.left_inv xs
  have z0:z p=x:=by change Φ (e.symm (e x),0)=x;rw [back,init]
  have φ0:φ p=e x:=congrArg (e:C→Y) z0
  have zc:ContinuousAt z p:=by
    apply ContinuousAt.comp (g:=Φ) (f:=fun q:ℝ×Y=>(e.symm q.2,q.1)) sm.continuous.continuousAt
    have cs:ContinuousAt (fun q:ℝ×Y=>q.2) p:=continuousAt_snd
    have cg:ContinuousAt ((e.symm:Y→C) ∘ (fun q:ℝ×Y=>q.2)) p:=(show ContinuousAt (e.symm:Y→C) p.2 from e.continuousAt_symm et).comp cs
    exact cg.prodMk (show ContinuousAt (fun q:ℝ×Y=>q.1) p from continuousAt_fst)
  have ec:ContinuousAt φ p:=(e.continuousAt (show z p∈e.source from z0.symm ▸ xs)).comp zc
  have rb:e x∈B:=Metric.mem_ball_self (A x).positive.2
  have good:∀ᶠ q in 𝓝 p,q.2∈e.target ∧ z q∈e.source ∧ φ q∈B:=by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_target.mem_nhds et),
      zc.preimage_mem_nhds (e.open_source.mem_nhds (z0.symm ▸ xs)),ec.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (φ0.symm ▸ rb))] with q ht hs hb
    exact ⟨ht,hs,hb⟩
  have chart:=the_true_global_material_angular_flow_in_a_native_chart_has_its_own_physical_velocity_and_the_literal_two_transported_chart_columns W Φ sm ic x
  have goodp:=good.self_of_nhds
  have write:=chart p goodp.1 goodp.2.1
  have ode:(fun q:ℝ×Y=>fderiv ℝ φ q (1,0))=ᶠ[𝓝 p] V ∘ φ:=by
    filter_upwards [good] with q h
    exact (chart q h.1 h.2.1).2.1.trans (read x (z q) h.2.1 h.2.2)
  have equation:=each_real_charged_gaussian_ball_has_the_electric_drift_equation_and_full_two_leg_oriented_magnetic_Killing_identity A owns Γ gs gp pde x (φ p) goodp.2.2
  have analytic:=the_true_two_angular_columns_of_a_smooth_chart_flow_have_zero_metric_time_derivative_when_their_own_native_velocity_satisfies_the_Killing_equation φ V G p du dv (write.1.of_le (by simp)) equation.2.1 equation.2.2.1 ode equation.2.2.2
  apply analytic.congr_of_eventuallyEq
  let line:=fun t:ℝ=>(t,e x)
  have ct:ContinuousAt line 0:=continuousAt_id.prodMk continuousAt_const
  have small:∀ᶠ t:ℝ in 𝓝 0,(line t).2∈e.target ∧ z (line t)∈e.source ∧ φ (line t)∈B:=ct.tendsto.eventually good
  filter_upwards [small] with t ht
  have orig:z (line t)=f t x:=by change f t (e.symm (e x))=f t x;rw [back]
  have origφ:φ (line t)=e (f t x):=congrArg (e:C→Y) orig
  have tangent:=(chart (line t) ht.1 ht.2.1).2.2 x xs rfl
  have gr:=each_genuine_original_charged_screen_chart_reads_one_global_electric_scalar_and_one_global_oriented_angular_faraday_form A x (f t x) (orig ▸ ht.2.1) (origφ ▸ ht.2.2) (mfderiv PC PC (f t) x u) (mfderiv PC PC (f t) x v)
  change actualOriginalChargedMagneticForm A (f t x) (mfderiv PC PC (f t) x u) (mfderiv PC PC (f t) x v)=G (φ (line t)) (fderiv ℝ φ (line t) (0,du)) (fderiv ℝ φ (line t) (0,dv))
  rw [origφ,tangent u,tangent v]
  exact gr.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_complete_genuine_material_drift_flow_of_the_charged_zero_gravity_end_preserves_its_actual_electric_scalar_and_material_faraday_two_form
