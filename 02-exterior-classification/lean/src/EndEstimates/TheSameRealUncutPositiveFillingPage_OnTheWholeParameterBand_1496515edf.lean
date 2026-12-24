import C30RTod5TheSameTrueHarmonicRindlerAndExtremeEndModelsInstallOneActualCofinalDoubleForTheEntirePositiveDeformationBandR3
import C30RTod5TheExactRetainedOldPhysicalPageCarriesItsOwnExistingSolverAndItsUnchangedWholeRimMetricR4
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S I J:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Fintype I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Ω" => (ℝ×ℝ)

/-- The retained positive copy, both chart inverses and the solver's native
chart are identified on one fixed open page *before* choosing the parameter,
height or solution. The field input is precisely the last assertion of the
true positive-band cofinal installation, with its same cut and original data. -/
theorem c30rTod6_the_physical_end_tensors_of_one_actual_installed_parameter_band_and_its_prescribed_chart_indices_supply_the_literal_regular_positive_page_and_all_native_metric_reads_simultaneously
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
 (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L I){band:Set ℝ}
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
 (sides:∀i,R.side i=Subtype.val ⁻¹' (e i).source)(old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c)
 (O:Set Q)(Oo:IsOpen O)(OK:O⊆c30rTod5SameOriginalCut e c)
 (retained:∀q (h:q∈O),(⟨q,OK h⟩:c30rTod5SameOriginalCut e c)∉R.baseClosed):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let K:=c30rTod5SameOriginalCut e c
 let d:=X.radius∘(Subtype.val:K→Q)
 let D:=ActualFillingDouble d
 let C:=A.closedWrittenDoubleCover.repackNative L
 letI:=C.sameChartedSpace d
 letI:=C.sameDoubleIsManifold d
 let Z:=W.actualWholePhysicalFill old terminal
 (∀q:K,q∉R.baseClosed→∀b p,q.val∈(extChartAt CutModel p).source→
   let x:=actualFillingDoubleIncl d b q
   let i:C30RTod5SignedFillIndex H J:=.inl (b,p)
   x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧ ∀s∈band,∀t:ℝ,
   Z.actualTensor s i (C.chart i x)=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,(extChartAt CutModel p) q.val)))→
 ∃P:OpenPartialHomeomorph Q D,P.source=O ∧
 (∀q (hq:q∈O),P q=actualFillingDoubleIncl d true ⟨q,OK hq⟩) ∧
 ContMDiffOn CutModel CutModel ∞ P P.source ∧ ContMDiffOn CutModel CutModel ∞ P.symm P.target ∧
 ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(j:D→C30RTod5SignedFillIndex H J),
 (∀x,A'.chart x=C.chart (j x))→
 (∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
 (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
 ∀p q,p∈P.source→q∈P.source→q∈(extChartAt CutModel p).source→
 let E:=extChartAt CutModel p
 P q∈(A'.chart (P p)).source ∧ A'.chart (P p) (P q)=E q ∧
 ∀s∈band,∀t:ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,E q))=
  c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,E q)):=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro K d D C Z raw
 letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
 letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
 have pos(q:Q)(oq:q∈O):0<X.radius q:=by
   refine lt_of_le_of_ne (X.rangeRadius q).1 (Ne.symm ?_)
   intro cut
   obtain ⟨i,qi,deep⟩:=(X.zeroSection q (OK oq)).mp cut
   have side:(⟨q,OK oq⟩:K)∈R.side i:=by rw [sides];exact qi
   apply retained q oq
   unfold C30RTod5ActualSameTruncationShellRoster.baseClosed
   have near:d (⟨q,OK oq⟩:K)≤R.hi i:=by change X.radius q≤R.hi i;rw [cut];exact ((R.loPositive i).trans (R.loLtHi i)).le
   exact mem_iUnion.mpr ⟨i,side,near⟩
 obtain ⟨P,src,read,_,Ps,Pi,_⟩:=c30rTod5_the_literal_unchanged_original_tube_is_smooth_in_both_signed_native_filling_copies K O Oo OK base X.radius X.continuousRadius pos A L W.nativeEnter W.native true
 refine ⟨P,src,read,Ps,Pi,?_⟩
 intro A' F j chart mark field p q ph qh qe E
 have po:p∈O:=src ▸ ph
 have qo:q∈O:=src ▸ qh
 let i:C30RTod5SignedFillIndex H J:=.inl (true,p)
 have jp:j (P p)=i:=by rw [read p po];exact mark ⟨p,OK po⟩ (pos p po)
 have cq:P q∈(C.chart i).source ∧ C.chart i (P q)=E q ∧
     ∀s∈band,∀t:ℝ,Z.actualTensor s i (C.chart i (P q))=
       c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,E q)):=by
   rw [read q qo]
   exact raw ⟨q,OK qo⟩ (retained q qo) true p qe
 have ch:A'.chart (P p)=C.chart i:=(chart _).trans (congrArg C.chart jp)
 refine ⟨ch.symm ▸ cq.1,by rw [ch];exact cq.2.1,?_⟩
 intro s hs t
 let z:=actualAxisRepack.symm (t,E q)
 have Ez:(actualAxisRepack z).2=E q:=by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
 have az:(F.nativeSharp s).metricAt 0 (P p) z=
     (F.nativeSharp s).metricAt 0 (P p) (actualFillingNativeADMRead (P p) (E q)):=by
   unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
   rw [Ez,ContinuousLinearEquiv.apply_symm_apply]
 change (F.nativeSharp s).metricAt 0 (P p) z=c30rGSharpFromOriginal N Qe p s z
 rw [az,F.nativeSharpReadsAllOriginalMetricSlots,field s hs,jp]
 exact (congrArg (Z.actualTensor s i) cq.2.1.symm).trans (cq.2.2 s hs t)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_physical_end_tensors_of_one_actual_installed_parameter_band_and_its_prescribed_chart_indices_supply_the_literal_regular_positive_page_and_all_native_metric_reads_simultaneously
