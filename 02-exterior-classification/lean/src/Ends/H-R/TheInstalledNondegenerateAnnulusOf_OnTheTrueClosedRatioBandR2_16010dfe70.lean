import C30RSeatEndsTheConformalPositiveGravityReceivingGermOfTheActualInstalledSwitchRetainsItsTwoTruePhysicalEndpointsItsOwnCutoffAndSymmetryOnTheSignedDoubleR2
import C30RSeatEndsTheLiteralCutoffOfTheInstalledRadialDoubleInBothGenuinePagesHasOneFixedRatioProfileAndAnActualUniformFirstDerivativeIndependentOfTheLateCut
import C30RSeatEndsEachGenuineExtremeRimOfTheActualCofinalPhysicalDoubleSuppliesItsPreciseInstalledRawAndCanonicallyDeformedCapGermsAndCutoffIncludingBothEndsOfItsClosedRatioBandR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{time:ℝ}
local notation "Q" => (C30RBase H)

/-- All three terms are identified on true open germs, including at the two
endpoints of the closed interpolation band. The parameterized cap is the
one installed in the same radial book, not an approximation to that cap. -/
theorem the_actual_nondegenerate_annulus_of_the_one_original_physical_double_assembles_its_scaled_nonlinear_switch_from_its_native_raw_and_cap_coordinate_readers_and_pays_its_own_cutoff
 {K:Set Q}{d:K→ℝ}{I Label:Type*}[Fintype Label]
 (N:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualFillingOriginalInteriorAndTerminalCharts d Q I Ω)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (R:C30RTod5ActualSameTruncationShellRoster A L Label){Spar:Set ℝ}(F:C30RTod5OriginalAngularCapSeed R Spar)
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)(s:ℝ)(sS:s∈Spar)
 (installed:∀j x,book.model j s x=F.producesIntrinsicCaps.writtenModel j s x)
 (j:I)(b:Bool)(p₀:Q)(g ε side:ℝ)(gp:0<g)(ep:0<ε)(ss:|side|=1)
 (lo:R.lo (R.label j)=g*ε/4)(hi:R.hi (R.label j)=3*g*ε/4)(h:E→E)(z:E)
 (raw model:Cov2):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let B:=book.physicalRoomBook (b,p₀) j
 let W:=B.physicalFilling
 let loc:C30RTod5ActualFillRoomIndex Q I:=.switch j (b,p₀)
 let Z:=fun w:E=>(actualAxisRepack (h w)).2
 let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
 let J:=actualChartJacobian h
 let pos:=fun w:E=>C.chart (W.home loc) (pts w)
 let pull:=fun (G:SpaceModel→Matrix Ix4 Ix4 ℝ)(w:E)=>(ε⁻¹^2) • ((J w).transpose*G (pos w)*J w)
 let active:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home loc))
 let old:=fun u:E=>c30rTod5RawFromOneActualOriginalHome N Qe C (.inr j) b p₀ s (actualAxisRepack u).2
 let cap:=fun u:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack u).2
 ContinuousAt h z→Z z∈(C.chart (.inr j)).target→pts z∈W.room loc→(1/4<axisRead 1 z)→
 (∀ᶠ w in 𝓝 z,(L.symm (Z w)).1=side*g*ε*(axisRead 1 w-1/4) ∧ IsUnit (J w).det ∧ J w 0 0≠0 ∧ ∀i:Ix3,J w 0 i.succ=0)→
 ((fun w=>(ε⁻¹^2) • actualCoordinatePull h old w)=ᶠ[𝓝 z]raw) →
 ((fun w=>(ε⁻¹^2) • actualCoordinatePull h cap w)=ᶠ[𝓝 z]model) →
 active=ᶠ[𝓝 z](fun w=>c30rTod5GenuineNativeTemporalCutoff (raw w) (model w) (originalPhysicalRatioCutoffProfile false w)) ∧
 raw z∈genuineTemporalTerminalMatrixRoom ∧ model z∈genuineTemporalTerminalMatrixRoom ∧ (active z).transpose=active z:=by
 intro C B W loc Z pts J pos pull active old cap hc tz rz band rows rg mg
 have home:W.home loc=.inr j:=rfl
 have kind:B.kind loc=.switch (R.label j):=rfl
 have kindW:W.kind loc=.switch (R.label j):=rfl
 have zc:ContinuousAt Z z:=continuous_snd.continuousAt.comp (actualAxisRepack.continuous.continuousAt.comp hc)
 have ptc:ContinuousAt pts z:=((C.chart (.inr j)).continuousOn_symm.continuousAt ((C.chart (.inr j)).open_target.mem_nhds tz)).comp zc
 have ir:∀ᶠ w in 𝓝 z,pts w∈W.room loc:=ptc ((W.openRoom loc).mem_nhds rz)
 have target:∀ᶠ w in 𝓝 z,Z w∈(C.chart (.inr j)).target:=zc ((C.chart (.inr j)).open_target.mem_nhds tz)
 have pe(w:E)(wt:Z w∈(C.chart (.inr j)).target):pos w=Z w:=by
   change C.chart (W.home loc) ((C.chart (.inr j)).symm (Z w))=_
   rw [home,(C.chart (.inr j)).right_inv wt]
 apply the_actual_registered_signed_switch_in_its_genuine_positive_gravity_coframe_reads_both_original_physical_endpoints_and_its_own_cutoff_on_the_whole_local_germ W loc (R.label j) kindW s sS z pts J ε ep.ne' raw model (originalPhysicalRatioCutoffProfile false)
 · filter_upwards [ir,rows] with w hw hr;exact ⟨hw,hr.2⟩
 · filter_upwards [target,rg] with w wt hg
   change (ε⁻¹^2) • ((J w).transpose*W.G loc s (pos w)*J w)=_
   rw [pe w wt];exact hg
 · filter_upwards [target,mg] with w wt hm
   change (ε⁻¹^2) • ((J w).transpose*W.M loc s (pos w)*J w)=_
   rw [pe w wt]
   change (ε⁻¹^2) • ((J w).transpose*book.model j s (Z w)*J w)=_
   rw [installed];exact hm
 · apply (the_cutoff_of_the_actual_installed_original_filling_and_its_differential_are_exactly_independent_of_the_true_radius_and_page_in_each_scaled_ratio_chart B loc (R.label j) kind false ε g ep gp pts z lo hi ?_).1
   filter_upwards [ir,target,rows,(axisRead 1).continuous.continuousAt (lt_mem_nhds band)] with w hw wt hr wb
   refine ⟨hw,?_⟩
   have eq:C.chart (.inr j) (pts w)=Z w:=(C.chart (.inr j)).right_inv wt
   have axis:(pts w).val.1=(L.symm (Z w)).1:=by
     rw [←eq];change _=(L.symm (L (A.writtenDoubleChart (.inr j) (pts w)))).1
     rw [L.symm_apply_apply];rfl
   have plus:|(pts w).val.1|=d (pts w).val.2:=by
     obtain ⟨⟨q,v⟩,he⟩:=(pts w).property
     have u:(pts w).val.1=(if q then d v else -d v):=(congrArg Prod.fst he).symm
     have uv:v=(pts w).val.2:=congrArg Prod.snd he
     rw [u,←uv];cases q <;>simp [abs_of_nonneg (A.dnonneg v)]
   change d (pts w).val.2=g*ε*(axisRead 1 w-1/4)
   rw [←plus,axis,hr.1]
   change (1:ℝ)/4 < axisRead 1 w at wb
   simp only [abs_mul,ss,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_pos (sub_pos.mpr wb)]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_nondegenerate_annulus_of_the_one_original_physical_double_assembles_its_scaled_nonlinear_switch_from_its_native_raw_and_cap_coordinate_readers_and_pays_its_own_cutoff
