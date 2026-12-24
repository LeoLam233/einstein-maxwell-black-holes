import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2
import C30RSeatEndsTheSameCountedExtremeChargedGaussianCapWithItsOwnMaterialPowerAndMetricJetDirectlyPaysEveryRetainedOrbitAndEveryRealClosedSwitchPointWithoutRescalingTheMetricR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "Ω" => (ℝ×ℝ)
open Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 0 in
theorem the_actual_extreme_charged_end_on_its_fixed_unmodified_receiving_roster_pays_every_retained_point_both_physical_solver_signs_without_spacetime_or_metric_germ_inputs
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (slopePower slopeSize l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (σ:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e (some c₀)).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))

 (pc:Continuous (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×↥c₀.val=>P.eval v.1 v.2))
 (es:letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
     let ee:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c₀.val):=e (some c₀)
     ContMDiffOn (RModel.prod PC) CutModel ∞ ee.symm ee.target)
(active:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c₀.val=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
  (fun k U d m=>OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d slopePower slopeSize m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B))
 (retained:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:(↥c₀.val)=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
   (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Q₀ s)) (Icc (1/2:ℝ) 1 ×ˢU) slopePower slopeSize d m) (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B)):

 ∃δ>0,∀(K:Set (C30RBase H))(d:(C30RBase H)→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) (C30RBase H) (Σ i:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val)) i) Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L (Option (edgeComponents R₀.sectionSet))){Spar:Set ℝ}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
 (oldDefault:Bool×(C30RBase H))(terminal:Σ i:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val)) i)(x:K)(page:Bool)(qe:x.val∈(e (some c₀)).source)
 (side:x∈R.side (some c₀))(after:R.hi (some c₀)<d x.val)
 (small:Real.exp (-((e (some c₀)) x.val).1)<δ)(h:ℝ→ℝ)(ρ lo hi cst:ℝ)
 (wait:Real.exp (-((e (some c₀)) x.val).1)-ρ∈Ioo lo hi)(hs:ContDiffAt ℝ 2 h (Real.exp (-((e (some c₀)) x.val).1)-ρ))
 (same:EqOn h (fun y=>cst+slopeSize*(ρ+y)^(-slopePower)) (Ioo lo hi))
 (j:C30RTod5SignedFillIndex H (Σ i:(Option (edgeComponents R₀.sectionSet)),(C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val)) i)),
 let pt:=actualFillingDoubleIncl (fun y:K=>d y.val) page x
 pt∈((A.closedWrittenDoubleCover.repackNative L).chart j).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt book oldDefault terminal (e (some c₀)) h ρ pt j:=by
 classical
 obtain ⟨cover,_⟩:=the_identical_original_extreme_cap_gaussian_clock_and_material_four_tensor_supply_the_cutoff_independent_retained_and_installed_power_curvatures_at_each_actual_spatial_point_and_written_physical_time τ Q₀ R₀ c₀ V Γ Φ P up A₀ tr slopePower slopeSize l η ηp gs gpos N e θ σ sign invP invΦ comm flight event pc ps es active retained

 obtain ⟨F₀,δ,m,dp,mp,pay⟩:=cover
 refine ⟨δ,dp,?_⟩
 intro K d L A R Spar book old terminal x page qe side after small h ρ lo hi cst wait hs same j pt xj

 obtain ⟨k,kf,rest⟩:=pay x.val qe (e (some c₀)).source (e (some c₀)).open_source qe 0 small
 let oldY:=((e (some c₀)) x.val).2
 let r:=Real.exp (-((e (some c₀)) x.val).1)
 let a:=c30rTod5CanonicalTravelSlots
 let ap:=chartAt Ω k
 let z:=a.symm (σ*r*0,(1:ℝ),ap (P.eval (σ*0) oldY))
 let t:=fun w:E=>σ*(a w).1/r
 let v:=fun w:E=>P.eval (-(σ*t w)) (ap.symm (a w).2.2)
 let oq:=fun w:E=>(e (some c₀)).symm (-Real.log (r*(a w).2.1),v w)
 let X₀:=originalChargedScaledCorotatingEvent V k Γ Φ r
 let written:=fun s=>restMassActualNativeSpacetimeTensorPull X₀ (c30rGlobalSharpTensor Q₀ s)
 obtain ⟨pre,zt,rz,_,atq,_,_,_,frame,obs⟩:=rest
 have price:ActualMaterialPowerSignsAt (written 1) r slopeSize slopePower m true z:=(pre 1 ⟨by norm_num,le_rfl⟩).2
 have rp:0<r:=Real.exp_pos _
 have zz:z 1=1:=by
   have v:r*(a z).2.1=r:=rz
   change r*(z 1)=r at v
   exact (mul_right_inj' rp.ne').mp (v.trans (mul_one r).symm)
 have sg:σ=1∨σ=-1:=by
   have n:(σ-1)*(σ+1)=0:=by nlinarith [sign]
   rcases mul_eq_zero.mp n with v|v
   · left;linarith
   · right;linarith
 have tim:∀ᶠ w in 𝓝 z,(r*σ)*t w=w 0:=by
   filter_upwards with w
   change r*σ*(σ*(w 0)/r)=w 0
   rcases sg with a|a <;> rw [a] <;> field_simp [rp.ne'] <;> ring
 have er:∀ᶠ w in 𝓝 z,oq w∈(e (some c₀)).source ∧ (e (some c₀)) (oq w)=(-Real.log (r*w 1),v w):=obs.mono (fun _ v=>⟨v.1,v.2.2.2.2.1⟩)
 have ev:X₀=ᶠ[𝓝 z]fun w=>(N.product (t w,oq w)).val:=obs.mono (fun _ v=>v.2.2.2.2.2)
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 have ax:oq z=x.val:=atq
 have oldroom:oq z∈(extChartAt CutModel x.val).source:=by rw [ax];exact mem_extChartAt_source _
 have fr:=frame.2 x.val oldroom
 apply book.the_true_unmodified_orbit_reader_at_the_actual_retained_point_on_either_physical_sheet_already_pays_both_original_solver_curvatures_on_its_own_installed_tensor old terminal (e (some c₀)) (some c₀) x side after page X₀ t oq z v written h r ρ lo hi cst slopeSize slopePower σ m rp mp (by rw [zz];norm_num) sg true frame.1 ev ax er zt tim price (by simpa only [zz,mul_one] using wait) (by simpa only [zz,mul_one] using hs) same fr.1 ?_ j xj
 filter_upwards with w
 simp [written]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_extreme_charged_end_on_its_fixed_unmodified_receiving_roster_pays_every_retained_point_both_physical_solver_signs_without_spacetime_or_metric_germ_inputs
