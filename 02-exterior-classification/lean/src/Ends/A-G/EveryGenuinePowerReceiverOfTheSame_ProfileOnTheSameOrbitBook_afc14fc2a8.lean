import C30RSeatEndsOneTrueScaledAngularAndTimeReceiverAutomaticallyPaysTheOriginalEvenProfileItsNativeSolverLocalSecondDerivativeWithoutAnotherSmoothChart
import C30RSeatEndsEveryPhysicalPointOnEitherActualRetainedSheetKeepsTheUnclippedOriginalEndRadiusOnTheEntireGenuineReceivingChartGermEvenAfterTheSignedCutHasSaturated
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

/-- Actual two signs read on a fixed material frame, with the power of
the *true* radial scale for each of the two normalizations. -/
def ActualMaterialPowerSignsAt (Z:Cov2)(ε k p c₀:ℝ)(ex:Bool)(z:SpaceTimeModel):Prop:=
 let a:=if ex then ε^(1-p) else ε^p
 let sl:=fun (v:ℝ)(w:SpaceTimeModel)(i:Ix3)=>if i=0 then
     (if ex then c30rTod5DegenerateScaledPowerSlope k p v (w 1) else c30rTod5ActualNondegenerateScaledPowerSlope k p v (w 1)) else 0
 0<stationaryGraphPressure Z (sl a) z ∧ 0<stationaryGraphPressure Z (sl (-a)) z ∧
 chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl a)) z≤ -(c₀*a) ∧
 c₀*a≤chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl (-a))) z

/-- The signs are for exactly the height tested by the old solver, in
any of its actual charts.  Both open radii on the two switch edges and
the unchanged portion (where the signed cutoff may have clipped) use
the same unrounded orbit depth of the fixed physical end. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_same_genuine_material_power_point_of_the_actual_filled_roster_gives_both_strict_signs_for_its_single_even_orbit_height_in_every_original_solver_room
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (old:Bool×C30RBase H)(terminal:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (x:ActualFillingDouble (fun y:K=>d y.val))(i j:C30RTod5SignedFillIndex H T)
 (Z:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)(h:ℝ→ℝ)
 (ε ρ lo hi B k p σ t c₀:ℝ)(ep:0<ε)(cp:0<c₀)(zp:0<z 1)(sig:σ=1∨σ=-1)(ex:Bool)
 (price:ActualMaterialPowerSignsAt Z ε k p c₀ ex z)
 (openF:∃O:Set SpaceTimeModel,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ F O)
 (ju:IsUnit (actualChartJacobian F z).det)(wait:ε*z 1-ρ∈Ioo lo hi)
 (hs:ContDiffAt ℝ 2 h (ε*z 1-ρ)):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let PS:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
 let G:=fun (n:C30RTod5SignedFillIndex H T)(w:SpaceTimeModel)=>(W.actualWholePhysicalFill old terminal).actualTensor 1 n (PS w)
 let U:=fun y:ActualFillingDouble (fun y:K=>d y.val)=>h (Real.exp (-(e y.val.2.val).1)-ρ)
 let m:=if ex then 1 else ε
 let u:=if ex then ε*σ else σ
 x∈(C.chart i).source→x∈(C.chart j).source→F z=actualAxisRepack.symm (0,C.chart i x)→
 Z=ᶠ[𝓝 z](fun w=>(m⁻¹^2) • ((actualChartJacobian F w).transpose*G i (F w)*actualChartJacobian F w))→
 EqOn h (fun y=>B+(if ex then k else -k)*(ρ+y)^(if ex then -p else p)) (Ioo lo hi)→
 (∀ᶠ w in 𝓝 z,u*(F w) 0=w 0+t ∧
     Real.exp (-(e ((C.chart i).symm (PS (F w))).val.2.val).1)=ε*w 1)→
 let w:=actualAxisRepack.symm (0,C.chart j x)
 let g(a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun y:ActualFillingDouble (fun y:K=>d y.val)=>a*U y)∘(C.chart j).symm)
 (∃V:Set SpaceModel,IsOpen V ∧ C.chart j x∈V ∧ ContDiffOn ℝ 2 (U∘(C.chart j).symm) V) ∧
 0<stationaryGraphPressure (G j) (g 1) w ∧ 0<stationaryGraphPressure (G j) (g (-1)) w ∧
 chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (g 1)) w<0 ∧
 0<chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (g (-1))) w:=by
 intro C PS G U m u xi xj center met same obs w g
 obtain ⟨O,Oo,Oz,fs⟩:=openF
 let r:=fun z:SpaceTimeModel=>Real.exp (-(e ((C.chart i).symm (PS z)).val.2.val).1)
 have rd:(r∘F)=ᶠ[𝓝 z](fun w:SpaceTimeModel=>ε*w 1):=obs.mono (fun _ visit=>visit.2)
 have rC:ContinuousAt (r∘F) z:=(continuousAt_const.mul (axisRead (1:Ix4)).continuous.continuousAt).congr_of_eventuallyEq rd
 have gap:r (F z)-ρ∈Ioo lo hi:=by rw [show r (F z)=ε*z 1 from rd.self_of_nhds];exact wait
 have raw:∀ᶠ w in 𝓝 z,(U∘(C.chart i).symm) (actualAxisRepack (F w)).2=h (ε*w 1-ρ):=by
   filter_upwards [rd] with w hw
   change h (r (F w)-ρ)=_
   exact congrArg (fun R:ℝ=>h (R-ρ)) hw
 obtain ⟨V,Vo,Vz,vs⟩:=c30r_the_genuine_regular_material_power_frame_pays_the_local_second_derivative_of_the_actual_same_old_spatial_height_without_an_extra_graph_chart F z (fs.contDiffAt (Oo.mem_nhds Oz)) ju ε ρ (U∘(C.chart i).symm) h hs raw
 have yi:(actualAxisRepack (F z)).2=C.chart i x:=by rw [center,ContinuousLinearEquiv.apply_symm_apply]
 have mp:0<m:=by dsimp only [m];split <;> first|exact ep|norm_num
 have result:=c30rTod5_the_actual_scaled_power_receipt_of_one_physical_inner_end_gives_the_same_even_graph_both_strict_signs_in_each_original_solver_room
   C S (W.actualWholePhysicalFill old terminal) W.one x i j xi xj Z F z U r h ε m ρ lo hi B k p σ t ep mp zp sig ex
   O V Oo Vo Oz (yi ▸ Vz) fs ju center vs rC gap met same
   (obs.mono (fun w hh=>⟨hh.1,hh.2,rfl⟩))
 let a:=if ex then ε^(1-p) else ε^p
 have ap:0<a:=by dsimp only [a];split <;> exact Real.rpow_pos_of_pos ep _
 have pos:=mul_pos cp ap
 obtain ⟨pu,pd,cu,cd⟩:=price
 apply result
 · intro b
   cases b <;> first|simpa only [Bool.false_eq_true,if_false,neg_one_mul] using pd|simpa only [if_true,one_mul] using pu
 · simpa only [if_true,one_mul] using lt_of_le_of_lt cu (neg_lt_zero.mpr pos)
 · simpa only [Bool.false_eq_true,if_false,neg_one_mul] using pos.trans_le cd
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_same_genuine_material_power_point_of_the_actual_filled_roster_gives_both_strict_signs_for_its_single_even_orbit_height_in_every_original_solver_room
