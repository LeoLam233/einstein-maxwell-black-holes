import C30RSeatEndsEveryStrictlyRetainedPhysicalPointOfTheActualCoreOrEndProvidesItsOwnOpenUnchangedOrbitNeighbourhoodAndBothInstalledFourTensorGermsR3
import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open C30RTod5ActualSameTruncationShellRoster
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {T E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q₀ : ActualNormalizedErnstPotentials H}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ}
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q : K=>d q.val) (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S : Set ℝ}


open C30RSeatEnds


open scoped Matrix.Norms.Elementwise
/-- The two retained copies really carry the *unclipped* logarithmic
radius in their actual native receiving charts.  This remains true when
the signed cut function has already saturated at one. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_actual_received_point_and_its_whole_neighbourhood_keep_the_unrounded_original_orbit_radius_in_either_unchanged_filled_sheet
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (i:I)(x:K)(side:x∈R.side i)(after:R.hi i<d x.val)
 (old:Bool×C30RBase H)(terminal:T)(b:Bool)(p:C30RBase H)
 {Y:Type*}[TopologicalSpace Y](e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (q:SpaceTimeModel→C30RBase H)(t:SpaceTimeModel→ℝ)(z:SpaceTimeModel)(ε:ℝ)(v:SpaceTimeModel→Y)
 (atx:q z=x.val)(qc:ContinuousAt q z)(ep:0<ε)(zp:0<z 1)
 (read:∀ᶠ w in 𝓝 z,q w∈e.source ∧ e (q w)=(-Real.log (ε*w 1),v w)):
 let _ : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let C:=A.closedWrittenDoubleCover.repackNative L
 let j:C30RTod5SignedFillIndex H T:=.inl (b,p)
 let a:=extChartAt CutModel p
 let P:=actualFillingDoubleIncl (fun y:K=>d y.val) b x
 let F:=fun w:SpaceTimeModel=>actualAxisRepack.symm (t w,a (q w))
 let pts:=fun w:SpaceTimeModel=>(C.chart j).symm (a (q w))
 let rad:=fun u:SpaceTimeModel=>Real.exp (-((e ((C.chart j).symm (actualAxisRepack u).2).val.2.val).1))
 x.val∈a.source→P∈(C.chart j).source ∧ pts z=P ∧
 F z=actualAxisRepack.symm (t z,C.chart j P) ∧ ContinuousAt (rad∘F) z ∧
 ∀ᶠ w in 𝓝 z,pts w∈(C.chart j).source ∧ ((pts w).val.2.val=q w) ∧
     (∃hq:q w∈K,pts w=actualFillingDoubleIncl (fun y:K=>d y.val) b ⟨q w,hq⟩) ∧
     q w∈e.source ∧ (e (pts w).val.2.val)=(-Real.log (ε*w 1),v w) ∧ rad (F w)=ε*w 1:=by
 intro inst C j a P F pts rad xp
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 have outside:x∉R.baseClosed:=by
   intro inside
   obtain ⟨i',other,le⟩:=mem_iUnion.mp inside
   have same:i'=i:=by
     by_contra h
     exact Set.disjoint_left.mp (R.sideDisjoint h) other side
   exact (not_le.mpr after) (same ▸ le)
 have orig:=W.originalMetricAtEachActualOldRoomAndEveryTime old terminal b p x outside xp
 have atz:pts z=P:=by
   change (C.chart j).symm (a (q z))=P
   rw [atx,←orig.2.1]
   exact (C.chart j).left_inv orig.1
 have cen:F z=actualAxisRepack.symm (t z,(C.chart j) P):=by
   change actualAxisRepack.symm (t z,a (q z))=_
   rw [atx,orig.2.1]
 obtain ⟨O,op,hit,ok⟩:=W.realOpenOrbitGermAtEachActualRetainedPoint p x outside xp
 have hz:q z∈O:=atx.symm ▸ hit
 have nz:∀ᶠ w:SpaceTimeModel in 𝓝 z,0<w 1:=(axisRead (1:Ix4)).continuous.continuousAt.eventually (Ioi_mem_nhds zp)
 have all:∀ᶠ w in 𝓝 z,pts w∈(C.chart j).source ∧ ((pts w).val.2.val=q w) ∧
     (∃hq:q w∈K,pts w=actualFillingDoubleIncl (fun y:K=>d y.val) b ⟨q w,hq⟩) ∧
     q w∈e.source ∧ e (pts w).val.2.val=(-Real.log (ε*w 1),v w) ∧ rad (F w)=ε*w 1:=by
   filter_upwards [qc.eventually (op.mem_nhds hz),read,nz] with w hw er positive
   obtain ⟨ey,h,clear⟩:=ok (q w) hw
   have real:=W.originalMetricAtEachActualOldRoomAndEveryTime old terminal b p ⟨q w,h⟩ clear ey
   let P₁:=actualFillingDoubleIncl (fun y:K=>d y.val) b ⟨q w,h⟩
   have pw:pts w=P₁:=by
     change (C.chart j).symm (a (q w))=P₁
     rw [show a (q w)=C.chart j P₁ from real.2.1.symm]
     exact (C.chart j).left_inv real.1
   have value:(pts w).val.2.val=q w:=by rw [pw];rfl
   refine ⟨pw.symm ▸ real.1,value,⟨h,pw⟩,er.1,by rw [value,er.2],?_⟩
   change Real.exp (-((e ((C.chart j).symm (actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).2).val.2.val).1))=_
   rw [ContinuousLinearEquiv.apply_symm_apply]
   change Real.exp (-(e (pts w).val.2.val).1)=ε*w 1
   rw [value,er.2,neg_neg,Real.exp_log (mul_pos ep positive)]
 have eq:(rad∘F)=ᶠ[𝓝 z](fun w:SpaceTimeModel=>ε*w 1):=all.mono (fun _ h=>h.2.2.2.2.2)
 have cont:ContinuousAt (fun w:SpaceTimeModel=>ε*w 1) z:=continuousAt_const.mul (axisRead (1:Ix4)).continuous.continuousAt
 exact ⟨orig.1,atz,cen,cont.congr_of_eventuallyEq eq,all⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_actual_received_point_and_its_whole_neighbourhood_keep_the_unrounded_original_orbit_radius_in_either_unchanged_filled_sheet
