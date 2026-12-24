import C30RSeatEndsTheActualOldMetricAndTheOneEndModelWithItsOwnCutoffOnAGenuineSwitchRoomDoNotUseTheOtherInactiveRoomIndices
import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2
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


/- The material test on a closed edge actually measures the physical
tensor installed at that point. Re-reading in the solver's independently
selected coordinate chart uses the same filling, without imposing an
equality of the two choices of inactive local-index defaults. -/
set_option maxHeartbeats 0 in
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_actual_closed_band_read_in_its_own_true_open_switch_and_then_on_the_same_solver_yields_both_curvature_signs_for_its_one_unrounded_profile
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (old localOld:Bool×C30RBase H)(terminal localTerm:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (pt:ActualFillingDouble (fun v:K=>d v.val))(F:SpaceTimeModel→SpaceTimeModel)(space:SpaceTimeModel→SpaceModel)(sp:∀w,(actualAxisRepack (F w)).2=space w)(z:SpaceTimeModel)
 (h:ℝ→ℝ)(ε ρ lo hi B k p σ c₀:ℝ)(ep:0<ε)(cp:0<c₀)(zp:0<z 1)(sig:σ=1∨σ=-1)(ex:Bool)
 (openF:∃O:Set SpaceTimeModel,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ F O)
 (ju:IsUnit (actualChartJacobian F z).det)(wait:ε*z 1-ρ∈Ioo lo hi)(hs:ContDiffAt ℝ 2 h (ε*z 1-ρ))
 (same:EqOn h (fun x=>B+(if ex then k else -k)*(ρ+x)^(if ex then -p else p)) (Ioo lo hi)):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let n:C30RTod5SignedFillIndex H T:=.inr localTerm
 let pts:=fun w=>(C.chart n).symm (space w)
 let J:=actualChartJacobian F
 let m:=if ex then 1 else ε
 let Z:=fun w:SpaceTimeModel=>m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill localOld localTerm).actualTensor 1 n (C.chart n (pts w))*J w)
 let c:=if ex then ε*σ else σ
 ∀(label:SpaceTimeModel→Y),pts z=pt→(F z) 0=0→
 pt∈R.physicalRoom (.switch localTerm localOld)→
 (∀ᶠ w in 𝓝 z,pts w∈(C.chart n).source ∧ (C.chart n) (pts w)=space w ∧
    e (pts w).val.2.val=(-Real.log (ε*w 1),label w))→
 (∀ᶠ w in 𝓝 z,c*(F w) 0=w 0)→ActualMaterialPowerSignsAt Z ε k p c₀ ex z→
 ∀j,pt∈(C.chart j).source→OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal e h ρ pt j:=by
 intro C n pts J m Z c label ptz time0 swLive regs tim price j xj
 have cx:=regs.self_of_nhds
 have zp':pt∈(C.chart n).source:=ptz ▸ cx.1
 have loc:C.chart n pt=space z:=by rw [←ptz];exact cx.2.1
 have ctr:F z=actualAxisRepack.symm (0,C.chart n pt):=by
   apply actualAxisRepack.injective
   rw [ContinuousLinearEquiv.apply_symm_apply]
   exact Prod.ext time0 ((sp z).trans loc.symm)
 obtain ⟨U,op,zU,fsm⟩:=openF
 have hf:ContinuousAt F z:=(fsm.contDiffAt (op.mem_nhds zU)).continuousAt
 have cc:ContinuousAt (fun w=>(actualAxisRepack (F w)).2) z:=(actualAxisRepack.continuous.continuousAt.comp (f:=F) hf).snd
 have cs:ContinuousAt space z:=by simpa only [sp] using cc
 have target:space z∈(C.chart n).target:=loc ▸ (C.chart n).map_source zp'
 have cp':ContinuousAt pts z:=((C.chart n).continuousAt_symm target).comp cs
 have now:pts z∈R.physicalRoom (.switch localTerm localOld):=ptz.symm ▸ swLive
 have stay:∀ᶠ w in 𝓝 z,pts w∈R.physicalRoom (.switch localTerm localOld):=
   cp'.tendsto.eventually ((R.physicalRoom_open (.switch localTerm localOld)).mem_nhds now)
 have metric:Z=ᶠ[𝓝 z]fun w=>m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor 1 n (space w)*J w):=by
   filter_upwards [regs,stay] with w visit live
   change m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill localOld localTerm).actualTensor 1 n (C.chart n (pts w))*J w)=_
   have e₁:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points localOld localTerm localTerm localOld 1 W.one (pts w) live
   have e₂:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points old terminal localTerm localOld 1 W.one (pts w) live
   have eq:(W.actualWholePhysicalFill localOld localTerm).actualTensor 1 n (C.chart n (pts w))=
       (W.actualWholePhysicalFill old terminal).actualTensor 1 n (C.chart n (pts w)):=e₁.trans e₂.symm
   rw [eq,visit.2.1]
 apply W.the_same_genuine_material_power_point_of_the_actual_filled_roster_gives_both_strict_signs_for_its_single_even_orbit_height_in_every_original_solver_room old terminal e pt n j Z F z h ε ρ lo hi B k p σ 0 c₀ ep cp zp sig ex price ⟨U,op,zU,fsm⟩ ju wait hs zp' xj ctr (by
    filter_upwards [metric] with w hw
    change Z w=m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor 1 n (actualAxisRepack (F w)).2*J w)
    rw [sp w];exact hw) same
 have nz:∀ᶠ w:SpaceTimeModel in 𝓝 z,0<w 1:=(axisRead (1:Ix4)).continuous.continuousAt.eventually (Ioi_mem_nhds zp)
 filter_upwards [regs,tim,nz] with w rg tt pos
 refine ⟨by simpa only [add_zero] using tt,?_⟩
 change Real.exp (-(e (((C.chart n).symm (actualAxisRepack (F w)).2).val.2.val)).1)=ε*w 1
 rw [sp w]
 change Real.exp (-(e (pts w).val.2.val).1)=ε*w 1
 rw [rg.2.2,neg_neg,Real.exp_log (mul_pos ep pos)]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_actual_closed_band_read_in_its_own_true_open_switch_and_then_on_the_same_solver_yields_both_curvature_signs_for_its_one_unrounded_profile
