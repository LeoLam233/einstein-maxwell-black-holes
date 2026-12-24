import C30RSeatEndsEveryGenuinePowerReceiverOfTheSameActualFilledEndGivesTheOldPhysicalSolverItsTwoTrueCurvatureSignsForTheOneUnroundedEvenProfileOnTheSameOrbitBook
import C30RSeatEndsThePhysicallyRetainedFilledSheetAtItsActualOldOrbitPointPaysTheGermAndEveryTrueFirstDerivativeOfTheBarrierMetricInBothCanonicalNormalizations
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

/-- This is the old solver's actual scalar test, not an inequality in a
separate material space. It is on its own other receiving chart j. -/
def OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (old:Bool×C30RBase H)(terminal:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(h:ℝ→ℝ)(ρ:ℝ)
 (x:ActualFillingDouble (fun y:K=>d y.val))(j:C30RTod5SignedFillIndex H T):Prop:=
 let C:=A.closedWrittenDoubleCover.repackNative L
 let U:=fun y:ActualFillingDouble (fun y:K=>d y.val)=>h (Real.exp (-(e y.val.2.val).1)-ρ)
 let w:=actualAxisRepack.symm (0,C.chart j x)
 let G:Cov2:=fun v=>(W.actualWholePhysicalFill old terminal).actualTensor 1 j (actualAxisRepack v).2
 let slope(a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun y:ActualFillingDouble (fun y:K=>d y.val)=>a*U y)∘(C.chart j).symm)
 (∃V:Set SpaceModel,IsOpen V ∧ C.chart j x∈V ∧ ContDiffOn ℝ 2 (U∘(C.chart j).symm) V) ∧
 0<stationaryGraphPressure G (slope 1) w ∧ 0<stationaryGraphPressure G (slope (-1)) w ∧
 chartVectorDivergence G (stationaryGraphNormalCoord G (slope 1)) w<0 ∧
 0<chartVectorDivergence G (stationaryGraphNormalCoord G (slope (-1))) w

/-- The actual retained point can lie on either page and its signed
defining function may already be constant. We use instead its original
orbit, its literal exponential radius, and its native chart. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_true_unmodified_orbit_reader_at_the_actual_retained_point_on_either_physical_sheet_already_pays_both_original_solver_curvatures_on_its_own_installed_tensor
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (old:Bool×C30RBase H)(terminal:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (i:I)(x:K)(side:x∈R.side i)(after:R.hi i<d x.val)(b:Bool)
 (X:SpaceTimeModel→M)(t:SpaceTimeModel→ℝ)(q:SpaceTimeModel→C30RBase H)(z:SpaceTimeModel)
 (v:SpaceTimeModel→Y)(written:ℝ→Cov2)(h:ℝ→ℝ)(ε ρ lo hi B k p σ c₀:ℝ)
 (ep:0<ε)(cp:0<c₀)(zp:0<z 1)(sig:σ=1∨σ=-1)(ex:Bool)
 (reg:PhysicalRegularAt X z)(event:X=ᶠ[𝓝 z]fun w=>(D.product (t w,q w)).val)(atx:q z=x.val)
 (read:∀ᶠ w in 𝓝 z,q w∈e.source ∧ e (q w)=(-Real.log (ε*w 1),v w))
 (zero:t z=0)(time:∀ᶠ w in 𝓝 z,(if ex then ε*σ else σ)*t w=w 0)
 (price:ActualMaterialPowerSignsAt (written 1) ε k p c₀ ex z)
 (wait:ε*z 1-ρ∈Ioo lo hi)(hs:ContDiffAt ℝ 2 h (ε*z 1-ρ))
 (same:EqOn h (fun y=>B+(if ex then k else -k)*(ρ+y)^(if ex then -p else p)) (Ioo lo hi)):
 let _:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let C:=A.closedWrittenDoubleCover.repackNative L
 let P:=actualFillingDoubleIncl (fun y:K=>d y.val) b x
 let p₀:=x.val
 let a:=extChartAt CutModel p₀
 let F:=fun w:SpaceTimeModel=>actualAxisRepack.symm (t w,a (q w))
 let m:=if ex then 1 else ε
 (∃O:Set SpaceTimeModel,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ F O)→
 ((fun w=>m⁻¹^2 • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ 1) w)=ᶠ[𝓝 z]written 1)→
 ∀j,P∈(C.chart j).source→OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal e h ρ P j:=by
 intro inst C P p₀ a F m openF calibrated j xj
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
 have xp:x.val∈a.source:=mem_extChartAt_source _
 have ys:ContMDiffAt STModel STModel ∞ (fun w=>D.product (t w,q w)) z:=by
   apply (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen _ z).mp
   exact reg.1.congr_of_eventuallyEq event.symm
 have pair:ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun w=>(t w,q w)) z:=by
   have r:=D.productInverseSmooth.contMDiffAt.comp z ys
   simpa only [Function.comp_apply,Function.comp_def,Equiv.symm_apply_apply] using r
 have qc:ContMDiffAt STModel CutModel ∞ q z:=contMDiffAt_snd.comp z pair
 let l:C30RTod5SignedFillIndex H T:=.inl (b,p₀)
 obtain ⟨xl,_,center,_,rd⟩:=W.the_actual_received_point_and_its_whole_neighbourhood_keep_the_unrounded_original_orbit_radius_in_either_unchanged_filled_sheet i x side after old terminal b p₀ e q t z ε v atx qc.continuousAt ep zp read xp
 obtain ⟨_,ju,phys⟩:=W.actualEndBeyondItsOwnUpperCutHasARealUnalteredInstalledMaterialTensorInEveryNativeReceivingChart i x side after old terminal b p₀ X t q z reg event atx xp
 have truecenter:F z=actualAxisRepack.symm (0,C.chart l P):=center.trans (congrArg (fun u:ℝ=>actualAxisRepack.symm (u,C.chart l P)) zero)
 have met:(written 1)=ᶠ[𝓝 z]fun w=>m⁻¹^2 • ((actualChartJacobian F w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor 1 l (actualAxisRepack (F w)).2*actualChartJacobian F w):=by
   filter_upwards [calibrated,phys 1 W.one] with w cal ph
   change written 1 w=m⁻¹^2 • ((actualChartJacobian F w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor 1 l (actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).2*actualChartJacobian F w)
   rw [ContinuousLinearEquiv.apply_symm_apply]
   exact cal.symm.trans ((congrArg (fun g:Matrix Ix4 Ix4 ℝ=>m⁻¹^2 • g) ph).symm)
 apply W.the_same_genuine_material_power_point_of_the_actual_filled_roster_gives_both_strict_signs_for_its_single_even_orbit_height_in_every_original_solver_room old terminal e P l j (written 1) F z h ε ρ lo hi B k p σ 0 c₀ ep cp zp sig ex price openF ju wait hs xl xj truecenter met same
 filter_upwards [time,rd] with w tw rw'
 constructor
 · change (if ex then ε*σ else σ)*(actualAxisRepack.symm (t w,a (q w))) 0=w 0+0
   have rt:(actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).1=t w:=congrArg Prod.fst (actualAxisRepack.apply_symm_apply _)
   change ((if ex then ε*σ else σ)*(actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).1)=w 0+0
   rw [rt,add_zero]
   exact tw
 · exact rw'.2.2.2.2.2
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_true_unmodified_orbit_reader_at_the_actual_retained_point_on_either_physical_sheet_already_pays_both_original_solver_curvatures_on_its_own_installed_tensor
