import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2
import C30RSeatEndsTheActualOldMetricAndTheOneEndModelWithItsOwnCutoffOnAGenuineSwitchRoomDoNotUseTheOtherInactiveRoomIndices
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
section
variable {K I J:Type*}[TopologicalSpace K]{d:K→ℝ}

/-- A normalized receiving frame is used only to evaluate the same
old even profile in its true signed collar. Both comparisons
transport to the physical solver's original chart with its actual
time-preserving covariance. -/
private theorem c30rTod6_the_same_true_scaled_material_power_payment_qualifies_the_actual_native_zero_on_its_own_physical_parameter
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)(S:Set ℝ)
    (W:ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)(ss:ℝ)(member:ss∈S)
    (x:ActualFillingDouble d)(i j:I)(xi:x∈(C.chart i).source)(xj:x∈(C.chart j).source)
    (Z:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (U:ActualFillingDouble d→ℝ)(r:SpaceTimeModel→ℝ)(h:ℝ→ℝ)
    (ε m ρ lo hi A k p σ t:ℝ)(ep:0<ε)(mp:0<m)(rp:0<z 1)
    (sig:σ=1 ∨ σ=-1)(extreme:Bool)
    (D:Set SpaceTimeModel)(E:Set SpaceModel)(Do:IsOpen D)(Eo:IsOpen E)
    (zD:z∈D)(Ey:C.chart i x∈E)
    (fc:ContDiffOn ℝ ∞ F D)(ju:IsUnit (actualChartJacobian F z).det)
    (Fz:F z=actualAxisRepack.symm (0,C.chart i x))
    (hc:ContDiffOn ℝ 2 (U∘(C.chart i).symm) E)
    (rC:ContinuousAt (r∘F) z)(rvalid:r (F z)-ρ∈Ioo lo hi):
    let PS:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
    let G(i:I):Cov2:=fun w=>W.actualTensor ss i (PS w)
    let U'(i:I):SpaceModel→ℝ:=U∘(C.chart i).symm
    let a:=fun b:Bool=>if b then (1:ℝ) else -1
    let power:=if extreme then -p else p
    let q:=if extreme then k else -k
    let c:=if extreme then ε*σ else σ
    let ζ:=if extreme then ε^(1-p) else ε^p
    let sl:=fun b w (i:Ix3)=>if i=0 then
      (if extreme then c30rTod5DegenerateScaledPowerSlope k p (a b*ζ) (w 1)
       else c30rTod5ActualNondegenerateScaledPowerSlope k p (a b*ζ) (w 1)) else 0
    (Z=ᶠ[𝓝 z] fun w=>(m⁻¹^2) •
      ((actualChartJacobian F w).transpose*G i (F w)*actualChartJacobian F w))→
    EqOn h (fun y=>A+q*(ρ+y)^power) (Ioo lo hi)→
    (∀ᶠ w in 𝓝 z,c*(F w) 0=w 0+t ∧ r (F w)=ε*w 1 ∧
      U' i (PS (F w))=h (r (F w)-ρ))→
    (∀b,0<stationaryGraphPressure Z (sl b) z)→
    chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl true)) z<0→
    0<chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl false)) z→
    let w:=actualAxisRepack.symm (0,C.chart j x)
    let p (a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun y:ActualFillingDouble d=>a*U y)∘(C.chart j).symm)
    (∃V:Set SpaceModel,IsOpen V ∧ C.chart j x∈V ∧ ContDiffOn ℝ 2 (U' j) V) ∧
    0<stationaryGraphPressure (G j) (p 1) w ∧ 0<stationaryGraphPressure (G j) (p (-1)) w ∧
    chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (p 1)) w<0 ∧
    0<chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (p (-1))) w:=by
  intro PS G U' a power q c ζ sl read eqH eqR press low high w p'
  let O:=PS⁻¹'(C.chart i).target
  have Oo:IsOpen O:=(C.chart i).open_target.preimage PS.continuous
  have atY:PS (F z)=C.chart i x:=by
    rw [Fz]
    change (actualAxisRepack (actualAxisRepack.symm (0,C.chart i x))).2=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have target:F z∈O:=by change PS (F z)∈(C.chart i).target;rw [atY];exact (C.chart i).map_source xi
  have gS(m n:Ix4):ContDiffOn ℝ ∞ (fun w=>G i w m n) O:=
    (W.glued_joint_within i m n).comp (contDiff_const.prodMk PS.contDiff).contDiffOn (fun _ h=>⟨member,h⟩)
  have gSign(y:SpaceTimeModel)(hy:y∈O):=(W.physical_sign_and_frame member (i:=i) hy)
  have spatialIn:(actualAxisRepack (F z)).2∈E:=by
    change PS (F z)∈E
    rw [atY]
    exact Ey
  have curved:=(c30rTod5_the_same_old_even_barrier_in_a_true_scaled_active_or_raw_receiving_germ_gets_both_original_strict_curvatures_with_its_independent_physical_metric_weight
      (G i) Z F z (U' i) h r ε m ρ lo hi A k p σ t ep mp rp sig extreme O D Oo Do zD target fc gS
      (fun y hy=>(gSign y hy).2.1) (fun y hy=>(gSign y hy).1) ju E Eo spatialIn hc
      read rC rvalid eqH eqR press low high)
  rw [Fz] at curved
  let T:=C.trueTransition j i
  let V:=C.trueTransitionDomain j i ∩ T ⁻¹' E
  have Vo:IsOpen V:=(C.true_transition_smooth j i).continuousOn.isOpen_inter_preimage (C.true_transition_domain_open j i) Eo
  have zV:C.chart j x∈V:=⟨(C.true_transition_reads_the_same_point j i x xj xi).1,
    by change T (C.chart j x)∈E;rw [show T (C.chart j x)=C.chart i x from
      (C.true_transition_reads_the_same_point j i x xj xi).2];exact Ey⟩
  have cj:ContDiffOn ℝ 2 (U' j) V:=by
    have ts:ContDiffOn ℝ 2 T V:=((C.true_transition_smooth j i).of_le (by simp)).mono inter_subset_left
    refine (hc.comp ts (fun w hw=>hw.2)).congr ?_
    intro w hw
    change U ((C.chart j).symm w)=U ((C.chart i).symm ((C.chart i) ((C.chart j).symm w)))
    rw [(C.chart i).left_inv (show (C.chart j).symm w∈(C.chart i).source from hw.1.2)]
  have changeRoom (b:Bool)
      (pos:0<stationaryGraphPressure (G i) (c30rHeightSlope (fun y=>a b*U' i y))
        (actualAxisRepack.symm (0,C.chart i x))):=
    c30rTod5_the_same_barrier_height_in_another_true_installed_chart_gives_the_actual_solver_all_of_its_pressure_and_curvature
      C S W ss member i j x xi xj (fun y=>a b*U y) E V Eo Vo Ey zV
      (contDiffOn_const.mul hc) (contDiffOn_const.mul cj) pos
  obtain ⟨pP,pL⟩:=changeRoom true curved.1
  obtain ⟨qP,qL⟩:=changeRoom false curved.2.1
  exact ⟨⟨V,Vo,zV,cj⟩,pP,qP,pL ▸ curved.2.2.1,qL ▸ curved.2.2.2⟩

end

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

def c30rTod6ActualSignedBarrierTestAtTheChosenTrueFillingParameter
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (ss:ℝ)(old:Bool×C30RBase H)(terminal:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(h:ℝ→ℝ)(ρ:ℝ)
 (x:ActualFillingDouble (fun y:K=>d y.val))(j:C30RTod5SignedFillIndex H T):Prop:=
 let C:=A.closedWrittenDoubleCover.repackNative L
 let U:=fun y:ActualFillingDouble (fun y:K=>d y.val)=>h (Real.exp (-(e y.val.2.val).1)-ρ)
 let w:=actualAxisRepack.symm (0,C.chart j x)
 let G:Cov2:=fun v=>(W.actualWholePhysicalFill old terminal).actualTensor ss j (actualAxisRepack v).2
 let slope(a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun y:ActualFillingDouble (fun y:K=>d y.val)=>a*U y)∘(C.chart j).symm)
 (∃V:Set SpaceModel,IsOpen V ∧ C.chart j x∈V ∧ ContDiffOn ℝ 2 (U∘(C.chart j).symm) V) ∧
 0<stationaryGraphPressure G (slope 1) w ∧ 0<stationaryGraphPressure G (slope (-1)) w ∧
 chartVectorDivergence G (stationaryGraphNormalCoord G (slope 1)) w<0 ∧
 0<chartVectorDivergence G (stationaryGraphNormalCoord G (slope (-1))) w

theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.c30rTod6_the_same_clipped_or_unclipped_end_point_and_its_own_signed_orbit_radius_return_both_comparisons_in_every_actual_solver_room
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (ss:ℝ)(member:ss∈S)(old:Bool×C30RBase H)(terminal:T){Y:Type*}[TopologicalSpace Y]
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
 let G:=fun (n:C30RTod5SignedFillIndex H T)(w:SpaceTimeModel)=>(W.actualWholePhysicalFill old terminal).actualTensor ss n (PS w)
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
 have result:=c30rTod6_the_same_true_scaled_material_power_payment_qualifies_the_actual_native_zero_on_its_own_physical_parameter
   C S (W.actualWholePhysicalFill old terminal) ss member x i j xi xj Z F z U r h ε m ρ lo hi B k p σ t ep mp zp sig ex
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

/-- Actual unmodified physical points need no deformation-dependent transition chosen in addition to their original canonical proper chart. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.c30rTod6_the_original_retained_orbit_events_supply_every_actual_solver_chart_both_signed_power_curvatures_at_the_parametric_tensor_it_really_uses
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (ss:ℝ)(member:ss∈S)(old:Bool×C30RBase H)(terminal:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (i:I)(x:K)(side:x∈R.side i)(after:R.hi i<d x.val)(b:Bool)
 (X:SpaceTimeModel→M)(t:SpaceTimeModel→ℝ)(q:SpaceTimeModel→C30RBase H)(z:SpaceTimeModel)
 (v:SpaceTimeModel→Y)(written:ℝ→Cov2)(h:ℝ→ℝ)(ε ρ lo hi B k p σ c₀:ℝ)
 (ep:0<ε)(cp:0<c₀)(zp:0<z 1)(sig:σ=1∨σ=-1)(ex:Bool)
 (reg:PhysicalRegularAt X z)(event:X=ᶠ[𝓝 z]fun w=>(D.product (t w,q w)).val)(atx:q z=x.val)
 (read:∀ᶠ w in 𝓝 z,q w∈e.source ∧ e (q w)=(-Real.log (ε*w 1),v w))
 (zero:t z=0)(time:∀ᶠ w in 𝓝 z,(if ex then ε*σ else σ)*t w=w 0)
 (price:ActualMaterialPowerSignsAt (written ss) ε k p c₀ ex z)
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
 ((fun w=>m⁻¹^2 • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ ss) w)=ᶠ[𝓝 z]written ss)→
 ∀j,P∈(C.chart j).source→c30rTod6ActualSignedBarrierTestAtTheChosenTrueFillingParameter W ss old terminal e h ρ P j:=by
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
 have met:(written ss)=ᶠ[𝓝 z]fun w=>m⁻¹^2 • ((actualChartJacobian F w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor ss l (actualAxisRepack (F w)).2*actualChartJacobian F w):=by
   filter_upwards [calibrated,phys ss member] with w cal ph
   change written ss w=m⁻¹^2 • ((actualChartJacobian F w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor ss l (actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).2*actualChartJacobian F w)
   rw [ContinuousLinearEquiv.apply_symm_apply]
   exact cal.symm.trans ((congrArg (fun g:Matrix Ix4 Ix4 ℝ=>m⁻¹^2 • g) ph).symm)
 apply W.c30rTod6_the_same_clipped_or_unclipped_end_point_and_its_own_signed_orbit_radius_return_both_comparisons_in_every_actual_solver_room ss member old terminal e P l j (written ss) F z h ε ρ lo hi B k p σ 0 c₀ ep cp zp sig ex price openF ju wait hs xl xj truecenter met same
 filter_upwards [time,rd] with w tw rw'
 constructor
 · change (if ex then ε*σ else σ)*(actualAxisRepack.symm (t w,a (q w))) 0=w 0+0
   have rt:(actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).1=t w:=congrArg Prod.fst (actualAxisRepack.apply_symm_apply _)
   change ((if ex then ε*σ else σ)*(actualAxisRepack (actualAxisRepack.symm (t w,a (q w)))).1)=w 0+0
   rw [rt,add_zero]
   exact tw
 · exact rw'.2.2.2.2.2

/-- The open image of the true switch itself ties the local default to the compact solver without ever inspecting unused charts. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.c30rTod6_the_genuinely_installed_closed_switch_delivers_both_strict_power_signs_for_the_same_s_parameter_even_when_inactive_book_defaults_differ
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (ss:ℝ)(member:ss∈S)(old localOld anchor:Bool×C30RBase H)(terminal localTerm:T){Y:Type*}[TopologicalSpace Y]
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (pt:ActualFillingDouble (fun v:K=>d v.val))(here:pt∈R.physicalRoom (.switch localTerm anchor))(F:SpaceTimeModel→SpaceTimeModel)(space:SpaceTimeModel→SpaceModel)(sp:∀w,(actualAxisRepack (F w)).2=space w)(z:SpaceTimeModel)
 (h:ℝ→ℝ)(ε ρ lo hi B k p σ c₀:ℝ)(ep:0<ε)(cp:0<c₀)(zp:0<z 1)(sig:σ=1∨σ=-1)(ex:Bool)
 (openF:∃O:Set SpaceTimeModel,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ F O)
 (ju:IsUnit (actualChartJacobian F z).det)(wait:ε*z 1-ρ∈Ioo lo hi)(hs:ContDiffAt ℝ 2 h (ε*z 1-ρ))
 (same:EqOn h (fun x=>B+(if ex then k else -k)*(ρ+x)^(if ex then -p else p)) (Ioo lo hi)):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let n:C30RTod5SignedFillIndex H T:=.inr localTerm
 let pts:=fun w=>(C.chart n).symm (space w)
 let J:=actualChartJacobian F
 let m:=if ex then 1 else ε
 let Z:=fun w:SpaceTimeModel=>m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill localOld localTerm).actualTensor ss n (C.chart n (pts w))*J w)
 let c:=if ex then ε*σ else σ
 ∀(label:SpaceTimeModel→Y),pts z=pt→(F z) 0=0→
 (∀ᶠ w in 𝓝 z,pts w∈(C.chart n).source ∧ (C.chart n) (pts w)=space w ∧
    e (pts w).val.2.val=(-Real.log (ε*w 1),label w))→
 (∀ᶠ w in 𝓝 z,c*(F w) 0=w 0)→ActualMaterialPowerSignsAt Z ε k p c₀ ex z→
 ∀j,pt∈(C.chart j).source→c30rTod6ActualSignedBarrierTestAtTheChosenTrueFillingParameter W ss old terminal e h ρ pt j:=by
 intro C n pts J m Z c label ptz time0 regs tim price j xj
 have cx:=regs.self_of_nhds
 have zp':pt∈(C.chart n).source:=ptz ▸ cx.1
 have loc:C.chart n pt=space z:=by rw [←ptz];exact cx.2.1
 have ctr:F z=actualAxisRepack.symm (0,C.chart n pt):=by
   apply actualAxisRepack.injective
   rw [ContinuousLinearEquiv.apply_symm_apply]
   exact Prod.ext time0 ((sp z).trans loc.symm)
 let O:Set SpaceModel:=(C.chart n) '' R.physicalRoom (.switch localTerm anchor)
 have ht: IsOpen O:=(C.chart n).isOpen_image_of_subset_source (R.physicalRoom_open (.switch localTerm anchor))
     (fun _ h=>R.physicalRoom_home (.switch localTerm anchor) h)
 have sc:ContinuousAt space z:=by
   have se:space=(fun w=>(actualAxisRepack (F w)).2):=funext (fun w=>(sp w).symm)
   rw [se]
   obtain ⟨V,vo,vz,fc⟩:=openF
   exact continuous_snd.continuousAt.comp (actualAxisRepack.continuous.continuousAt.comp
     ((fc.contDiffAt (vo.mem_nhds vz)).continuousAt))
 have inO:∀ᶠ w in 𝓝 z,space w∈O:=sc (ht.mem_nhds (show space z∈O from ⟨pt,here,loc⟩))
 have metric:Z=ᶠ[𝓝 z]fun w=>m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor ss n (space w)*J w):=by
   filter_upwards [regs,inO] with w visit wn
   change m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill localOld localTerm).actualTensor ss n (C.chart n (pts w))*J w)=_
   obtain ⟨y,hy,yw⟩:=wn
   have xy:pts w=y:=by
     dsimp only [pts]
     rw [←yw,(C.chart n).left_inv (R.physicalRoom_home (.switch localTerm anchor) hy)]
   have hit:pts w∈R.physicalRoom (.switch localTerm anchor):=xy.symm ▸ hy
   have a:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
       localOld localTerm localTerm anchor ss member (pts w) hit
   have b:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points
       old terminal localTerm anchor ss member (pts w) hit
   have eq:=a.trans b.symm
   rw [eq,visit.2.1]
 apply W.c30rTod6_the_same_clipped_or_unclipped_end_point_and_its_own_signed_orbit_radius_return_both_comparisons_in_every_actual_solver_room ss member old terminal e pt n j Z F z h ε ρ lo hi B k p σ 0 c₀ ep cp zp sig ex price openF ju wait hs zp' xj ctr (by
    filter_upwards [metric] with w hw
    change Z w=m⁻¹^2 • ((J w).transpose*(W.actualWholePhysicalFill old terminal).actualTensor ss n (actualAxisRepack (F w)).2*J w)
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
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.c30rTod6_the_original_retained_orbit_events_supply_every_actual_solver_chart_both_signed_power_curvatures_at_the_parametric_tensor_it_really_uses
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.c30rTod6_the_genuinely_installed_closed_switch_delivers_both_strict_power_signs_for_the_same_s_parameter_even_when_inactive_book_defaults_differ
