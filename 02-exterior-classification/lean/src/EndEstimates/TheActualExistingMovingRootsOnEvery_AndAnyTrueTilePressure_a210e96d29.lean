import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3
import C30RSeatSpin.OriginalPhysicalTheSameStationaryErnstScalarIsJointlyContinuousOnTheTrueQuotientAndReadsEveryActualRetainedTimeR4
import C30RTod6ThePressureOfOnePhysicalReferenceClockIsIndependentOfTheReceivingStationaryTileOfEachActualRetainedRootAtAnyOfItsGenuineTimes
import C30RTod6TheRealTimelikeOriginalOrbitBoundsTheFullNativeAngleOfItsContactGraphWithEveryFixedTemporalClockBeforeChoosingTheVanishingParameter
import C30RSeatSpin.OriginalPhysicalTheSameRetainedPositiveGraphsCarryTheirActualUncutContactPriceWithoutASecondLapseAssumptionR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

local instance : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold

private def tod6OuterChart (p:C30RBase H):OpenPartialHomeomorph (C30RBase H) SpaceModel where
  toPartialEquiv := extChartAt CutModel p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt (I:=CutModel) p
  continuousOn_invFun := continuousOn_extChartAt_symm (I:=CutModel) p

/-- No outer asymptotic bound depending on the parameter cutoff is
asked for here. On one fixed genuinely timelike original sphere the
actual native contact gives the full normal price, and the one common
reference pressure can have been measured in *any* genuine receiving
chart of that same filling. -/
theorem c30rTod6_the_actual_outer_timelike_compact_needs_only_its_real_moving_filling_contacts_and_some_true_reference_pressure_to_pay_its_entire_boundary_angle_down_to_zero
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (K O:Set (C30RBase H))(kc:IsCompact K)(oo:IsOpen O)(ko:K⊆O)
    (tim:∀p∈K,0<c30rOldKillingNormAtBase N p ∧ c30rOldKillingNormAtBase N p<1)
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
    [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
    (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(op:∀n,O⊆(P n).source)
    (pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
    (ac:∀n k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart k).symm ((A n).chart k).target)
    (s:ℕ→ℝ)(u:∀n,B n→ℝ)(uc:∀n k,ContDiffOn ℝ 2 (u n∘((A n).chart k).symm) ((A n).chart k).target)
    (pos:∀n,((F n).nativeSharp (s n)).pressureAdmissible 0 (u n))
    (contact:∀n q,q∈K→0≤c30rTod5NativeSharpContactGap (F n)
       (fun r b=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm b)) (s n) (u n) (P n q))
    (read:∀n p,p∈K→∀x∈O,x∈(extChartAt CutModel p).source→
         P n x∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n x)=(extChartAt CutModel p) x ∧
         ∀t:ℝ,(F n).G (s n) (P n p) ((extChartAt CutModel p) x)=c30rGSharpFromOriginal N Q p (s n) (actualAxisRepack.symm (t,(extChartAt CutModel p) x)))
    (w:C30RBase H→ℝ)(ws:ContMDiffOn CutModel RModel ∞ w O)(c a:ℝ)(ap:0<a):
    ∃m≥1,∀n,s n∈Icc (0:ℝ) (1/2)→∀p∈K,
      (∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(G:Cov2)(t:ℝ),p∈E.source ∧
        C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k G ∧
        a≤graphActualClockSquare G (c30rTod5TrueComparisonClock (w∘E.symm) c) (actualAxisRepack.symm (t,E p)))→
      let y:=c30rModelCenter H p;let h:=c30rNativeHeight H (fun x=>u n (P n x)) p
      let z:=c30rHeightPoint h y;let G:=c30rGSharpFromOriginal N Q p (s n)
      let θ:=c30rTod5TrueComparisonClock (c30rNativeHeight H w p) c;
      -chartB G z (stationaryGraphNormalCoord G (c30rHeightSlope h) z) (graphActualTemporalObserver G θ z)∈Icc 1 m:=by
  classical
  obtain ⟨β,bp,D,dp,force⟩:=c30rTod6_on_any_true_timelike_spatial_compact_every_positive_contact_graph_pays_its_actual_comparison_angle_for_any_reference_time_with_a_pressure_floor_all_the_way_to_zero N Q K kc tim
  let m:=2*D*((Real.sqrt a)⁻¹*(Real.sqrt β)⁻¹)
  refine ⟨max 1 m,le_max_left _ _,?_⟩
  intro n sn p pk other y h z G θ
  obtain ⟨E,k',G',t',pE,written,price⟩:=other
  obtain ⟨b,bc,near⟩:=c30rTod2_the_same_fixed_physical_height_pads_smoothly_on_each_actual_retained_positive_page
     (P n) (pi n) K O kc oo ko (op n) w ws
  have wc(k:B n):ContDiffOn ℝ 2 (b∘((A n).chart k).symm) ((A n).chart k).target:=
    (contMDiffOn_iff_contDiffOn.mp (bc.comp_contMDiffOn (ac n k))).of_le (by simp)
  let e:=tod6OuterChart p
  let k:=P n p
  let J:=(A n).chart k
  have ep:p∈e.source:=mem_extChartAt_source _
  have pq:=read n p pk p (ko pk) ep
  have yp:y∈J.target:=by
    have e0:J k=y:=pq.2.1
    rw [←e0];exact J.map_source pq.1
  have mat:C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O e k G:=by
    intro x xo xe
    obtain ⟨xs,same,rd⟩:=read n p pk x xo xe
    refine ⟨xs,same,?_⟩
    intro t
    let v:=e x
    have eq:((F n).nativeSharp (s n)).metricAt 0 k (actualAxisRepack.symm (t,v))=
       ((F n).nativeSharp (s n)).metricAt 0 k (actualFillingNativeADMRead k v):=by
      simp only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact eq.trans (((F n).nativeSharpReadsAllOriginalMetricSlots (s n) 0 k v).trans (rd t))
  have eW:=c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
     (A n) (F n) (s n) (P n) E O oo (op n) p (ko pk) pE k' G' w b wc (near p pk) written t' c
  have cW:=c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
     (A n) (F n) (s n) (P n) e O oo (op n) p (ko pk) ep k G w b wc (near p pk) mat (h y) c
  have pc:a≤graphActualClockSquare G θ z:=(price.trans_eq eW).trans_eq cW.symm
  let V:=e.target∩e.symm ⁻¹' O
  have Vo:IsOpen V:=e.continuousOn_symm.isOpen_inter_preimage e.open_target oo
  have yv:y∈V:=⟨e.map_source ep,by change e.symm (e p)∈O; rw [e.left_inv ep];exact ko pk⟩
  have hEq:EqOn h (u n∘J.symm) V:=by
    intro v vV
    have rr:=read n p pk (e.symm v) vV.2 (e.map_target vV.1)
    have jx:J (P n (e.symm v))=v:=rr.2.1.trans (e.right_inv vV.1)
    exact congrArg (u n) ((congrArg J.symm jx.symm).trans (J.left_inv rr.1)).symm
  have dw:DifferentiableAt ℝ h y:=((uc n k).contDiffAt (J.open_target.mem_nhds yp)).differentiableAt (by simp) |>.congr_of_eventuallyEq ((Vo.eventually_mem yv).mono (fun _ hv=>hEq hv))
  let Ln:=fun r v=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm v)
  have scale:Ln (s n) k=c30rSourceL N Q p (s n) (c30rBaseOrigin H p):=by
    dsimp only [Ln,k]
    rw [(P n).left_inv (op n (ko pk))]
    have ss:=c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
       N Q p (s n) 0 y (e.map_source ep)
    change c30rTod2OriginalStationaryComparisonL N Q (s n) (e.symm (e p))=c30rSourceL N Q p (s n) (c30rBaseOrigin H p) at ss
    rwa [e.left_inv ep] at ss
  obtain ⟨_,Pp,_,_,gap⟩:=c30rTod2_the_same_late_filled_contact_cap_is_the_actual_uncut_measured_lapse_to_mass_inequality
      N Q (A n) (F n) Ln (s n) ⟨sn.1,sn.2.trans (by norm_num)⟩ k p (u n) (fun x=>u n (P n x)) (tim p pk).2
      V Vo yv pq.2.1 hEq (fun t=>pq.2.2 t) scale (pos n)
  have ν:=force p pk (s n) sn (fun x=>u n (P n x)) dw Pp (gap.mpr (contact n p pk)) θ a ap pc
  obtain ⟨W,wo,yw,_,_,wb,_⟩:=c30rTod2_the_actual_positive_page_and_its_padded_comparison_clock_keep_one_literal_written_reserve_at_every_true_height
     (P n) e J O oo (op n) p (ko pk) ep G (((F n).nativeSharp (s n)).metricAt 0 k) w b c (near p pk) mat
  have wr:DifferentiableAt ℝ (w∘e.symm) y:=((wc k).contDiffAt (J.open_target.mem_nhds yp)).differentiableAt (by simp) |>.congr_of_eventuallyEq ((wo.eventually_mem yw).mono (fun _ hv=>(wb hv).symm))
  let π:SpaceTimeModel→L[ℝ] SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  have sp:π z=y:=c30rHeightPoint_spatial _ _
  have wr':DifferentiableAt ℝ (w∘e.symm) (π z):=sp.symm ▸ wr
  have θt:fderiv ℝ θ z (eAxis 0)=1:=by
    exact congrFun (c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height (w∘e.symm) c z wr') (0:Ix4)
  exact ⟨(ν θt).1,(ν θt).2.trans (le_max_right 1 m)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_outer_timelike_compact_needs_only_its_real_moving_filling_contacts_and_some_true_reference_pressure_to_pay_its_entire_boundary_angle_down_to_zero
