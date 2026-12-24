import C30RSeatEndsTheActualMetricAndFaradayFormOfTheSameCountedZeroGravityEndConvergeWithLinearErrorInEveryNativeJetOnEveryCompactAnnulusOfItsTrueNormalizedCorotatingChartR3
import C30RSeatEndsAllGenuineReceivingAnglesOfTheSameCompactCorotatingMaterialAnnulusTogetherControlEveryActualScalarJetOfItsLinearADMErrorUniformlyInItsTruePhaseR2
import C30RSeatEndsTheActualSignedPhysicalScalarOnOneOrdinaryGaussianAngleRetainsItsUniformAllTimeLinearJetPriceAtEveryFiniteReferenceRadiusBeforeAnyCorotationR2

open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


/-- The bounded representatives of the *true* material motion act trivially
on the actual horizon potential value, which is a scalar. Positive radial
readings are always at the original four-dimensional event. -/
theorem the_same_original_spacetime_scalar_converges_in_every_jet_of_its_genuine_corotating_extreme_annulus_to_its_own_stationary_horizon_trace
 [IsManifold PC ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(J:ℝ→ℝ×C→M)(A:(k:C)→OriginalNativeChargedHorizonRoom H J k)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(ic:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)
 (grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))(inv:∀s y,Γ (Φ (y,s))=Γ y)(per:∃T>0,∀y,Φ (y,T)=y)
 (v:M→ℝ)(g:ℝ×(ℝ×C)→ℝ)(sg:ContMDiff (RModel.prod (RModel.prod PC)) RModel ∞ g)
 (δ:ℝ)(dp₀:0<δ)(positive:∀r∈Ioo (0:ℝ) δ,∀t y,g (r,t,y)=v (J r (t,y)))
 (trace:∀s y,g (0,0,Φ (y,s))=g (0,0,y))
 (raw:∀k:C,let e:=chartAt Ω k
   let L:=fun z:E=>g (axisRead 1 z,axisRead 0 z,e.symm (chargedGaussianAngleProjection z))
   ∃d>0,∃a>0,Metric.closedBall (e k) a⊆e.target ∧ ActualTrueNearHorizonWordPrice
      (originalChargedGaussianWrittenRoom d (Metric.ball (e k) a)) L):
 ∀(i:C)(K:Set E),IsCompact K→(∀z∈K,0<axisRead 1 z ∧ chargedGaussianAngleProjection z∈(chartAt Ω i).target)→
 ∃η>0,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
 |gncActualOrdinaryWord I (fun w=>v (originalChargedScaledCorotatingEvent J i Γ Φ ε w)-
       g (0,0,(chartAt Ω i).symm (chargedGaussianAngleProjection w))) z|≤L*ε:=by
 classical
 intro i K kc good
 choose d dp a ap target rates using raw
 obtain ⟨T,tp,all⟩:=per
 obtain ⟨f,phase⟩:=the_actual_periodic_material_action_has_one_compact_representative_of_each_original_logarithmic_phase_simultaneously_on_the_whole_angle Φ grp T tp all
 let g':=fun ε:ℝ=>fun z:E=>v (originalChargedScaledCorotatingEvent J i Γ Φ ε z)
 let h':=fun z:E=>g (0,0,(chartAt Ω i).symm (chargedGaussianAngleProjection z))
 apply a_finite_cover_of_true_local_transfer_rooms_for_the_same_original_scalar_gives_the_uniform_full_linear_jet_price_on_the_actual_corotating_annulus (Icc 0 T) K isCompact_Icc kc f (fun ε _=>(phase ε).1) g' h'
 intro p hp
 have lp:=good p.2 hp.2
 obtain ⟨k,B,bp,O,oo,op,sp,maps,live⟩:=
   an_arbitrary_actual_phase_and_positive_launch_point_has_a_genuine_smooth_receiving_gaussian_room_with_a_finite_ratio_bound_and_its_own_original_angle_width A a ap Γ gs W Φ sm ic i p lp.1 lp.2
 let e:=chartAt Ω k
 let b:=Metric.ball (e k) (a k)
 let V:=originalChargedGaussianWrittenRoom B b
 let Vγ:=chargedGaussianAngleProjection ⁻¹' b
 let L:=fun z:E=>g (axisRead 1 z,axisRead 0 z,e.symm (chargedGaussianAngleProjection z))
 let Ψ:=actualChargedCorotatingReceiver i k Γ Φ
 let G:=fun ε:ℝ=>L∘actualNHDilation ε
 let h:=L∘actualNHReferenceRadialScaleCL 0
 have angleLive:MapsTo chargedGaussianAngleProjection Vγ e.target:=fun _ hx=>target k (Metric.ball_subset_closedBall hx)
 have Ls:ContDiffOn ℝ ∞ L Vγ:=by
   have y:ContMDiffOn STModel PC ∞ (fun z:E=>e.symm (chargedGaussianAngleProjection z)) Vγ:=
     (contMDiffOn_chart_symm (I:=PC) (x:=k)).comp (contMDiff_iff_contDiff.mpr chargedGaussianAngleProjection.contDiff).contMDiffOn angleLive
   have hf:ContMDiffOn STModel (RModel.prod (RModel.prod PC)) ∞ (fun z:E=>(axisRead 1 z,axisRead 0 z,e.symm (chargedGaussianAngleProjection z))) Vγ:=((contMDiff_iff_contDiff.mpr (axisRead 1).contDiff).contMDiffOn).prodMk
      (((contMDiff_iff_contDiff.mpr (axisRead 0).contDiff).contMDiffOn).prodMk y)
   exact contMDiffOn_iff_contDiffOn.mp (sg.comp_contMDiffOn hf)
 have vo:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 obtain ⟨η,ηp,rate⟩:=the_entire_genuine_gaussian_time_line_on_any_finite_radial_ratio_interval_keeps_the_all_order_linear_price_of_the_same_actual_scalar_and_its_zero_time_zero_radius_limit
    b Metric.isOpen_ball (d k) (dp k) L Ls (rates k) B bp
 let t:=min η (δ/(B+1))
 have Bp:0<B+1:=by linarith
 have small{ε:ℝ}(ep:ε∈Ioo (0:ℝ) t):ε∈Ioo (0:ℝ) η:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 refine ⟨O,V,Ψ,G,h,t,oo,op,vo,lt_min ηp (div_pos dp₀ Bp),sp,maps,
   fun ε ep=>rate.smooth ε (small ep),rate.limit,?_,?_,?_⟩
 · intro C₀ _ hs I;obtain ⟨m,mp,hM⟩:=rate.rate I
   exact ⟨m,mp,fun ε ep z hz=>hM ε (small ep) z (hs hz)⟩
 · intro ε ep z ho
   have pr:=live (f ε,z) ho
   let w:=Ψ (f ε,z)
   let X:=originalChargedGaussianAngularWriter J k
   have exactPoint:X (actualNHDilation ε w)=originalChargedScaledCorotatingEvent J i Γ Φ ε z:=
    the_original_corotating_event_of_any_small_actual_dilation_is_literally_the_same_spacetime_event_in_the_bounded_phase_receiving_gaussian_chart J i k Γ Φ inv ε (f ε) ep.1 z pr.1 (phase ε).2 pr.2.2.1
   have wr:axisRead 1 w=Γ ((chartAt Ω i).symm (chargedGaussianAngleProjection z))*axisRead 1 z:=by
     simp [w,Ψ,actualChargedCorotatingReceiver,originalChargedNativePhaseVector,originalLinearPhaseReading,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have wb:axisRead 1 w<B:=(maps ho).1.2
   have rd:axisRead 1 (actualNHDilation ε w)∈Ioo (0:ℝ) δ:=by
     rw [(actualNH_same_native_dilation_axis_reads ε w).2.1]
     refine ⟨mul_pos ep.1 (by rw [wr];exact mul_pos (gp _) pr.1),?_⟩
     exact (mul_lt_mul_of_pos_left (wb.trans (lt_add_one B)) ep.1).trans ((lt_div_iff₀ Bp).mp (ep.2.trans_le (min_le_right _ _)))
   rw [show g' ε z=v (originalChargedScaledCorotatingEvent J i Γ Φ ε z) from rfl,←exactPoint]
   exact (positive _ rd _ _).symm
 · rintro ⟨s,z⟩ hz
   have real:=live (s,z) hz
   let y:=(chartAt Ω i).symm (chargedGaussianAngleProjection z)
   let t₀:=s-Real.log (axisRead 1 z)
   have foot:chargedGaussianAngleProjection (Ψ (s,z))=e (Φ (y,t₀)):=by
     ext <;>simp [Ψ,actualChargedCorotatingReceiver,originalLinearPhaseReading,originalChargedNativePhaseVector,y,t₀,e,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
   have low(w:E):axisRead 1 (actualNHReferenceRadialScaleCL 0 w)=0 ∧
      axisRead 0 (actualNHReferenceRadialScaleCL 0 w)=0 ∧
       chargedGaussianAngleProjection (actualNHReferenceRadialScaleCL 0 w)=chargedGaussianAngleProjection w:=by
     constructor
     · simp [actualNHReferenceRadialScaleCL,chargedGaussianAngleProjection,axisRead,eAxis]
     constructor
     · simp [actualNHReferenceRadialScaleCL,chargedGaussianAngleProjection,axisRead,eAxis]
     · ext <;>simp [actualNHReferenceRadialScaleCL,chargedGaussianAngleProjection,axisRead,eAxis]
   have w:=low (Ψ (s,z))
   change g (0,0,y)=g (axisRead 1 _,axisRead 0 _,e.symm (chargedGaussianAngleProjection _))
   rw [w.1,w.2.1,w.2.2,foot,e.left_inv real.2.2.1]
   exact (trace t₀ y).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_spacetime_scalar_converges_in_every_jet_of_its_genuine_corotating_extreme_annulus_to_its_own_stationary_horizon_trace
