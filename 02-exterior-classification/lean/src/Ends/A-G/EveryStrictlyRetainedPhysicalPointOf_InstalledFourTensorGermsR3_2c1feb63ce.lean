import C30RSeatEndsEitherGenuineUnalteredCopyOfTheFilledMetricOnItsActualNativeReceivingChartHasTheExactOriginalPhysicalFourTensorOnTheWholeSpacetimeRecutR4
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

/-- Even if the compact truncation is not open, its actual old core chart
and the actual receiving orbit chart have the same zero-clock coordinate.
Consequently each retained point really has a neighbourhood in the full
orbit carrier, not merely a relatively open set of the truncated side. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.realOpenOrbitGermAtEachActualRetainedPoint
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (p:C30RBase H)(x:K)(retained:x∉R.baseClosed):
 let _:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 x.val∈e.source→∃O:Set (C30RBase H),IsOpen O ∧ x.val∈O ∧
 ∀y∈O,y∈e.source ∧ ∃h:y∈K,(⟨y,h⟩:K)∉R.baseClosed:=by
 intro inst e xp
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
 let u:=A.core p
 let w:=fun y:C30RBase H=>L.symm (e y)
 let lift:=fun y:C30RBase H=>u.symm (w y)
 have core:x∈u.source:=W.nativeEnter p x (C30RTod5PhysicalEndModelsForTheSameRadialRoster.genuineOldDistancePositive R x retained) xp
 have eq:w x.val=u x:=by
   rw [show w x.val=L.symm (e x.val) from rfl,←(W.native p x core).2,L.symm_apply_apply]
 have mid:w x.val∈u.target:=eq.symm ▸ u.map_source core
 have left:lift x.val=x:=by change u.symm (w x.val)=x;rw [eq,u.left_inv core]
 have ec':ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ e x.val:=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using xp)
 have ec:ContinuousAt e x.val:=ec'.continuousAt
 have wc:ContinuousAt w x.val:=L.symm.continuous.continuousAt.comp ec
 have lc:ContinuousAt lift x.val:=(u.symm.continuousAt mid).comp wc
 have closed:IsClosed R.baseClosed:=isClosed_iUnion_of_finite R.nativeClosed
 have holds:∀ᶠ y in 𝓝 x.val, y∈e.source ∧ ∃h:y∈K,(⟨y,h⟩:K)∉R.baseClosed:=by
   have rc:lift x.val∉R.baseClosed:=by rw [left];exact retained
   filter_upwards [(isOpen_extChartAt_source p).mem_nhds xp,wc.eventually (u.open_target.mem_nhds mid),lc.eventually (closed.isOpen_compl.mem_nhds rc)] with y ey wy ry
   have ux:lift y∈u.source:=u.map_target wy
   have ny:=W.native p (lift y) ux
   have same:(lift y).val=y:=by
     apply e.injOn ny.1 ey
     rw [←ny.2]
     change L (u (u.symm (w y)))=e y
     rw [u.right_inv wy];exact L.apply_symm_apply _
   refine ⟨ey,?_⟩
   rw [←same]
   exact ⟨(lift y).property,ry⟩
 obtain ⟨O,sub,op,atx⟩:=mem_nhds_iff.mp holds
 exact ⟨O,op,atx,sub⟩

/-- The retained test uses the closed switch on each of its exact edges.
Beyond that edge the shell label, the inequality at the actual point and
disjointness of the original sides pay the whole open unaltered germ. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualEndBeyondItsOwnUpperCutHasARealUnalteredInstalledMaterialTensorInEveryNativeReceivingChart
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (l:I)(x:K)(side:x∈R.side l)(after:R.hi l<d x.val)
 (old:Bool×C30RBase H)(terminal:T)(b:Bool)(p:C30RBase H)(X:SpaceTimeModel→M)
 (t:SpaceTimeModel→ℝ)(q:SpaceTimeModel→C30RBase H)(z:SpaceTimeModel)
 (reg:PhysicalRegularAt X z)(event:X=ᶠ[𝓝 z]fun w=>(D.product (t w,q w)).val)
 (actual:q z=x.val):
 let _:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 let i:C30RTod5SignedFillIndex H T:=.inl (b,p)
 let F:=fun w:SpaceTimeModel=>actualAxisRepack.symm (t w,e (q w))
 x.val∈e.source→ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
 ∀s∈S,(fun w:SpaceTimeModel=>(actualChartJacobian F w).transpose*
   (W.actualWholePhysicalFill old terminal).actualTensor s i (e (q w))*actualChartJacobian F w)
     =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s):=by
 intro inst e i F xp
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
 have retained:x∉R.baseClosed:=by
   intro h
   obtain ⟨l',other,dist⟩:=mem_iUnion.mp h
   have id:l'=l:=by
     by_contra no
     exact Set.disjoint_left.mp (R.sideDisjoint no) other side
   exact (not_le.mpr after) (id ▸ dist)
 obtain ⟨O,op,self,good⟩:=W.realOpenOrbitGermAtEachActualRetainedPoint p x retained xp
 have ys:ContMDiffAt STModel STModel ∞ (fun w=>D.product (t w,q w)) z:=by
   apply (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen _ z).mp
   exact reg.1.congr_of_eventuallyEq event.symm
 have pair:ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun v=>(t v,q v)) z:=by
   have h:=D.productInverseSmooth.contMDiffAt.comp z ys
   simpa only [Function.comp_apply,Function.comp_def,Equiv.symm_apply_apply] using h
 have qc:ContMDiffAt STModel CutModel ∞ q z:=contMDiffAt_snd.comp z pair
 have qhit:q z∈O:=actual.symm ▸ self
 exact W.unchangedActualSheetIsTheOriginalFourTensorOnItsWholeMaterialRecut old terminal b p X t q z reg event
   ((qc.continuousAt.eventually (op.mem_nhds qhit)).mono (fun w hw=>good _ hw))
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.realOpenOrbitGermAtEachActualRetainedPoint
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualEndBeyondItsOwnUpperCutHasARealUnalteredInstalledMaterialTensorInEveryNativeReceivingChart
