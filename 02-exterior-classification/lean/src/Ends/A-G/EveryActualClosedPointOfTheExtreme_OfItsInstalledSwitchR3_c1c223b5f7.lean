import C30RSeatEndsTheActualPointOfAnInstalledMixedOrOrdinaryActiveShellHasExactlyItsSignedBlowupCoordinatesOnBothRealOverlappingFillChartsAndTheSameOriginalMaterialMarkR4
import C30RSeatEndsOneUniformLateDepthAdmitsTheRealChargedGaussianRadiusAlongTheWholeMovingAngularBodyAtEveryPhysicalStationaryTime
import C30RSeatEndsEveryTimeAboveOneGenuineDegenerateSignedSwitchPointHasItsExactPhysicalScaledReceiverUsingTheActualMovingAngularLabelOfThatSameOrbitR3
import C30RSeatEndsTheSameCompactPhysicalPowerAndJetCoverAutomaticallyStaysInsideItsActualSignedGaussianWritersAtEveryPointOfBothClosedSwitchEdges

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {Q I:Type*}[TopologicalSpace Q][T2Space Q][ChartedSpace SpaceModel Q][Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

theorem every_actual_closed_extreme_switch_point_at_any_clock_time_lies_in_a_paid_launch_window_and_reads_the_original_physical_material_radius_and_the_same_doubled_point
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
 (i:I)[ChartedSpace Ω (Y i)][CompactSpace (Y i)](P:StationaryFlow (Y i))(Γ:Y i→ℝ)
 (gs:Continuous Γ)(gp:∀y,0<Γ y)(l η:ℝ)(ηp:0<η)(ball:Y i→Set Ω)
 (Power Jet:Y i→Set Ω→ℝ→ℝ→Prop)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:Y i=>chartAt Ω k) (fun _=>univ) ball Power Jet):
 ∃(F:Finset (Y i))(K:Y i→Set (Y i))(δ m₀ B:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B ∧
 ∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 {Lb:Type*}[Fintype Lb](R:C30RTod5ActualSameTruncationShellRoster A L Lb)
 (j₀:J i)(home:Bool×Q)(g σ:ℝ),0<g→σ^2=1→
 (∀s,(p i) s=g*(Real.exp (-s)-Real.exp (-(c i)))) →
 ∀(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (T:ℝ),let j:Σ i,J i:=⟨i,j₀⟩
 let ε:=c30rTod5OriginalRatioScale false (c i)
 let C:=A.closedWrittenDoubleCover.repackNative L
 let w:=C.chart (.inr j) point
 let ξ:=(L.symm w).1
 let old:=(θ i j₀).symm (L.symm w).2
 let r:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let side:ℝ:=if ξ<0 then -1 else 1
 point∈R.physicalRoom (.switch j home)→R.lo (R.label j)=g*(ε/4)→R.hi (R.label j)=g*(3*ε/4)→
 R.lo (R.label j)≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi (R.label j)→ε<δ→
 ∃k∈F,let a:=chartAt Ω k
 let U:=a '' K k
 let β:=a (P.eval (σ*T) old)
 let z:=c30rTod5CanonicalTravelSlots.symm (σ*ε*T,r/ε,β)
 let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ i j₀) k
 let actual:=(actualAxisRepack (h z)).2
 let y:=P.eval (-(c30rTod5CanonicalTravelSlots z).1/ε) (a.symm (c30rTod5CanonicalTravelSlots z).2.2)
 y=old ∧ y∈(θ i j₀).source ∧ (e i) point.val.2.val=(-Real.log r,y) ∧
 actualAxisRepack (h z)=(T,w) ∧ actual∈(C.chart (.inr j)).target ∧ (C.chart (.inr j)).symm actual=point ∧
 actual∈C.trueTransitionDomain (.inr j) (.inl home) ∧ (C.chart (.inr j)).symm actual∈R.physicalRoom (.switch j home) ∧
 (axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1 ×ˢU ∧ chargedGaussianAngleProjection z∈ball k ∧
 l < -Real.log (ε*axisRead 1 z) ∧ Γ y*(ε*axisRead 1 z)∈Ioo (0:ℝ) η ∧ side^2=1 ∧
 ∃rp m rj M:ℝ,ε<rp ∧ m₀≤m ∧ ε<rj ∧ M≤B ∧ Power k U rp m ∧ Jet k U rj M:=by
 classical
 obtain ⟨d,dp,admit⟩:=a_single_late_hit_of_the_original_compact_extreme_horizon_controls_the_physical_Gaussian_radius_and_the_true_log_cut_on_both_closed_edges_without_bounding_the_time Γ gs gp η l ηp
 obtain ⟨F,K,δ,m₀,B,dδ,mp,bp,cover,pay⟩:=uniform
 refine ⟨F,K,min δ d,m₀,B,lt_min dδ dp,mp,bp,?_⟩
 intro c p φ D L A dom read Lb lf R j₀ home g σ gpos sig shape point T j ε C w ξ old r side live lo hi pl ph late
 have source:point∈(C.chart (.inr j)).source:=R.physicalRoom_home (.switch j home) live
 have bound:w∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source source
 have back:(C.chart (.inr j)).symm w=point:=(C.chart (.inr j)).left_inv source
 have decode:=c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ D L A dom read j g gpos shape w bound
 have ht:(L.symm w).2∈(θ i j₀).target:=decode.2.2.1
 have ys:old∈(θ i j₀).source:=(θ i j₀).map_target ht
 have rebuilt:L (ξ,(θ i j₀) old)=w:=by
   change L ((L.symm w).1,(θ i j₀) ((θ i j₀).symm (L.symm w).2))=w
   rw [(θ i j₀).right_inv ht];exact L.apply_symm_apply w
 have xi:ξ=point.val.1:=by
   change (L.symm (L (A.writtenDoubleChart (.inr j) point))).1=point.val.1
   rw [L.symm_apply_apply];rfl
 have absd:|point.val.1|=D.radius point.val.2.val:=by
   obtain ⟨⟨b,q⟩,rel⟩:=point.property
   have first:point.val.1=(if b then D.radius q.val else -D.radius q.val):=(congrArg Prod.fst rel).symm
   have sec:q=point.val.2:=congrArg Prod.snd rel
   have pos:0≤D.radius q.val:=A.dnonneg q
   rw [first,←sec];cases b <;> simp [abs_of_nonneg pos]
 have ll:g*(ε/4)≤|ξ|:=by rw [xi,absd,←lo];exact pl
 have hh:|ξ|≤g*(3*ε/4):=by rw [xi,absd,←hi];exact ph
 have base:=every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark e c p θ D L A dom read R j home g gpos shape point live (θ i j₀) P ll hh ys
 obtain ⟨_,_,_,_,rr,_,_,_,_,_,oldcoord,_,_,_,_,_⟩:=base
 have ep:0<ε:=by change 0<4*Real.exp (-(c i));positivity
 obtain ⟨k,kf,kin⟩:=cover (P.eval (σ*T) old)
 obtain ⟨kc,ks,uc,us,rp,m,rj,M,dr,mm,dj,mb,pow,jet⟩:=pay k kf
 have lk:P.eval (σ*T) old∈(chartAt Ω k).source:=(ks kin).1
 have phys:=the_original_charged_extreme_signed_switch_has_a_true_scaled_preimage_above_every_spatial_point_and_every_real_physical_time_in_its_own_moving_angular_room
   L ε σ g ξ T ep sig gpos ll hh P (θ i j₀) old k lk
 obtain ⟨slots,tm,ratio,er,rp0,undo,recovery,ds⟩:=phys
 refine ⟨k,kf,?_⟩
 intro a U β z h actual y
 have same:y=old:=undo
 have evt:actualAxisRepack (h z)=(T,w):=recovery.trans (congrArg (fun h:SpaceModel=>(T,h)) rebuilt)
 have ax:actual=w:=congrArg Prod.snd evt
 have width:ε*axisRead 1 z=r:=er
 have ratio':axisRead 1 z∈Icc (1/2:ℝ) 1:=ratio
 have inU:β∈U:=⟨_,kin,rfl⟩
 have az:chargedGaussianAngleProjection z=β:=congrArg Prod.snd slots
 have geo:=admit ε ⟨ep,late.trans_le (min_le_right _ _)⟩ r rr old
 have onCore:point∈(C.chart (.inl home)).source:=(R.physicalRoom_old home (.switch j home) (by trivial)) live
 have cross:w∈C.trueTransitionDomain (.inr j) (.inl home):=by
   refine ⟨bound,?_⟩
   change (C.chart (.inr j)).symm w∈(C.chart (.inl home)).source
   rw [back];exact onCore
 have δe:ε<δ:=late.trans_le (min_le_left _ _)
 refine ⟨same,same.symm ▸ ys,?_,evt,ax.symm ▸ bound,?_,ax.symm ▸ cross,?_,⟨ratio',az.symm ▸ inU⟩,az.symm ▸ us inU,?_,?_,ds,rp,m,rj,M,δe.trans_le dr,mm,δe.trans_le dj,mb,pow,jet⟩
 · rw [same];exact oldcoord
 · rw [ax,back]
 · rw [ax,back];exact live
 · rw [width];exact geo.1
 · rw [width,same];exact geo.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_closed_extreme_switch_point_at_any_clock_time_lies_in_a_paid_launch_window_and_reads_the_original_physical_material_radius_and_the_same_doubled_point
