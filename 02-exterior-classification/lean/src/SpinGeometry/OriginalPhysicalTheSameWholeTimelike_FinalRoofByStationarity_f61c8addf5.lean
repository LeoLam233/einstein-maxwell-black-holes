import C30RSeatSpin.OriginalPhysicalTheSameActualUncutSharpNormalForcesTransverseCrossingOfEachTrueMaterialFibre
import C30RSeatEndsTheRegularFourDimensionalMaterialWriterOfAnUntouchedOriginalEndDeterminesItsActualSmoothInvertibleClockAndOrbitCoordinateChangeInsideAnyNativeOldRoomOnItsWholeGermR4
import integration_tod3.RestActualGraphNativeAdaptedLapse
import C30RSeatSpin.OriginalPhysicalTheActualNormalizedPositiveZoomReadsAllOriginalTangentPairsAndPaysItsOwnRegularPhysicalFlightAtEveryMeasuredPointR2
import C30RSeatSpin.OriginalPhysicalTheTrueOpenSharpCoreTileContainsEveryTimeTranslateOfTheSamePhysicalOrbitEvenAtZeroParameter
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! The time hand and the spatial velocity used in the final fibre crossing
come from the derivative of the original product event: the Lorentz price
of the material trajectory is taken in that same raw room. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.Recovery
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Q" => (C30RBase H)

local notation "Ω" => (ℝ×ℝ)

/-- At every true time of the stationary tube, the same uncut graph has a transverse derivative along a timelike
material orbit transversally. The clock and spatial velocity are both
differentiated in the genuine coordinate change of its own original event. -/
theorem c30rTod2_an_actual_timelike_material_trajectory_remains_transverse_to_the_same_uncut_sharp_graph_clock_at_every_true_time
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (X:E→M)(clock:E→ℝ)(orb:E→Q)(ray:ℝ→E)(t a b:ℝ)(v:E)
    (reg:PhysicalRegularAt X (ray t))
    (same:X=ᶠ[𝓝 (ray t)] fun z=>(N.product (clock z,orb z)).val)
    (velocity:HasDerivAt ray v t)
    (clk:clock∘ray=ᶠ[𝓝 t] fun s=>a*s+b)
    (negative:chartB (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0))
      (ray t) v v<0):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ w →
    c30rZeroPhysicalGraphLaw N Qe (orb (ray t)) (c30rNativeHeight H w (orb (ray t))) →
    ∃d:ℝ,HasDerivAt (fun s=>w (orb (ray s))) d t ∧ d≠a:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro ws law
  let z:=ray t
  let q:=orb z
  let e:=extChartAt CutModel q
  let F:E→E:=fun y=>actualAxisRepack.symm (clock y,e (orb y))
  have qs:q∈e.source:=mem_extChartAt_source q
  obtain ⟨Fs,_,slots,_,germ⟩:=
    the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ
      N Qe X clock orb q z reg same qs
  let dF:=fderiv ℝ F z
  let y:=dF v
  let P:=actualAxisRepack.toContinuousLinearMap
  have FD:DifferentiableAt ℝ F z:=Fs.differentiableAt (by simp)
  have row:HasDerivAt (F∘ray) y t:=FD.hasFDerivAt.comp_hasDerivAt t velocity
  have first:HasDerivAt (clock∘ray) (actualAxisRepack y).1 t:=by
    have d:=((ContinuousLinearMap.fst ℝ ℝ V).comp P).hasFDerivAt.comp_hasDerivAt t row
    apply d.congr_of_eventuallyEq
    filter_upwards [] with s
    exact (congrArg Prod.fst (slots (ray s))).symm
  have trueClock:HasDerivAt (clock∘ray) a t:=by
    have aff:HasDerivAt (fun s:ℝ=>a*s+b) a t:=by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id t).const_mul a).add_const b
    exact aff.congr_of_eventuallyEq clk
  have yp:(actualAxisRepack y).1=a:=first.unique trueClock
  let u:V:=(actualAxisRepack y).2
  have second:HasDerivAt (e∘(orb∘ray)) u t:=by
    have d:=((ContinuousLinearMap.snd ℝ ℝ V).comp P).hasFDerivAt.comp_hasDerivAt t row
    apply d.congr_of_eventuallyEq
    filter_upwards [] with s
    exact (congrArg Prod.snd (slots (ray s))).symm
  have rep:y=actualAxisRepack.symm (a,u):=by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    exact Prod.ext yp rfl
  let h:=c30rNativeHeight H w q
  let c:=c30rModelCenter H q
  let G:=c30rGSharpFromOriginal N Qe q 0
  let z₀:=actualAxisRepack.symm ((0:ℝ),e q)
  have iz:c30rInsideSource H q z₀:=by
    change (actualAxisRepack z₀).2∈e.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact e.map_source qs
  have stable(a:ℝ):G (actualAxisRepack.symm (a,e q))=G z₀:=by
    have tr:actualAxisRepack.symm (a,e q)=z₀+a • eAxis 0:=by
      apply actualAxisRepack.injective
      rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_translate]
      change (a,e q)=((actualAxisRepack z₀).1+a,(actualAxisRepack z₀).2)
      rw [show actualAxisRepack z₀=((0:ℝ),e q) from actualAxisRepack.apply_symm_apply _,zero_add]
    rw [tr]
    exact (c30rTrueSourceScalarFlow N Qe q z₀ iz a 0).2
  have center:G (F z)=G (c30rHeightPoint h c):=by
    change G (actualAxisRepack.symm (clock z,e q))=G (actualAxisRepack.symm (w (e.symm (e q)),e q))
    exact (stable (clock z)).trans (stable (w (e.symm (e q)))).symm
  have eqraw:actualCoordinatePull F G z=
      restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0) z:=(germ 0).self_of_nhds
  have raw:chartB (actualCoordinatePull F G) z v v<0:=by
    have eB:chartB (actualCoordinatePull F G) z v v=
        chartB (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0)) z v v:=by
      simp only [chartB,eqraw]
    rw [eB]; exact negative
  have nv:chartB G (F z) y y<0:=by
    change chartB G (F z) (fderiv ℝ F z v) (fderiv ℝ F z v)<0
    rw [←rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F G z FD v v]
    exact raw
  have eqslot:chartB G (F z) y y=chartB G (c30rHeightPoint h c) y y:=by
    simp only [chartB,center]
  have neg:chartB G (c30rHeightPoint h c) (actualAxisRepack.symm (a,u)) (actualAxisRepack.symm (a,u))<0:=by
    rw [←rep,←eqslot]
    exact nv
  have pc:ContinuousAt (orb∘ray) t:=by
    let Xi:=fun x:E=>N.product (clock x,orb x)
    have Cxi:ContMDiffAt STModel STModel ∞ Xi z:=
      (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen Xi z).mp
        (reg.1.congr_of_eventuallyEq same.symm)
    have pXi:ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun x:E=>(clock x,orb x)) z:=by
      simpa only [Function.comp_def,Xi,Equiv.symm_apply_apply] using
        N.productInverseSmooth.contMDiffAt.comp z Cxi
    exact (contMDiffAt_snd.comp z pXi).continuousAt.comp velocity.continuousAt
  exact c30rTod2_the_true_physical_stationary_sharp_tangent_of_the_same_uncut_section_cannot_be_the_timelike_material_fibre_derivative
    N Qe w gap (orb∘ray) t a u ws law pc second neg


theorem c30rTod2_the_actual_positive_zoom_time_column_transverses_the_same_uncut_sharp_height_on_its_entire_measured_stationary_time_window
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (w:Q→ℝ)(gap:∀p∈H.outside,c30rOriginalF H p<1)
    (X:E→M)(μ ν κ ε σ:ℝ)(y:Ω)(x:V)(orb:E→Q)(O:Opens E)(t:ℝ):
    let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
    let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 0) μ ν κ ε y
    let r:=fun s:ℝ=>actualAxisRepack.symm (s,x)
    let z:=r t
    z∈O →
    (∀u∈O,X (f u)=(N.product (σ*axisRead 0 u,orb u)).val) →
    ContMDiffAt STModel STModel ∞ X (f z) →
    IsUnit (G z).det → G z 0 0<0 →
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ w →
    c30rZeroPhysicalGraphLaw N Qe (orb z) (c30rNativeHeight H w (orb z)) →
    ∃d:ℝ,HasDerivAt (fun s=>w (orb (r s))) d t ∧ d≠σ:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro f G r z nz events XR det timelike ws law
  let U:E→M:=X∘f
  let C:=fun v:E=>σ*axisRead 0 v
  let orig:=c30rGlobalSharpTensor Qe 0
  have FS:ContDiff ℝ ∞ f :=
    contDiff_const.add ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.const_smul ε)
  have FR:ContMDiffAt STModel STModel ∞ f z:=contMDiffAt_iff_contDiffAt.mpr FS.contDiffAt
  have tay:=c30rTod2_the_same_true_normalized_positive_physical_zoom_reads_all_original_tensor_pairs_and_supplies_its_actual_full_rank_spacetime_flight
    orig X μ ν κ ε y z det
  have reg:PhysicalRegularAt U z:=⟨XR.comp z FR,tay.2.1⟩
  have same:U=ᶠ[𝓝 z] fun u:E=>(N.product (C u,orb u)).val:=by
    filter_upwards [O.isOpen.mem_nhds nz] with u Uu
    exact events u Uu
  have r0(s:ℝ):axisRead 0 (r s)=s:=by
    rw [←actual_axisRepack_time,show actualAxisRepack (r s)=(s,x) from actualAxisRepack.apply_symm_apply _]
  have derive:HasDerivAt r (eAxis 0) t:=by
    have der:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    change HasDerivAt r (actualAxisRepack.symm ((1:ℝ),(0:V))) t at der
    have e0:=congrArg actualAxisRepack.symm actual_axisRepack_axis0
    rw [ContinuousLinearEquiv.symm_apply_apply] at e0
    rwa [←e0] at der
  have clk:C∘r=ᶠ[𝓝 t] fun s=>σ*s+0:=by
    filter_upwards [] with s
    change σ*axisRead 0 (r s)=σ*s+0
    rw [r0,add_zero]
  let D:=mfderiv STModel STModel U z
  let P:=restMassActualNativeSpacetimeTensorPull U orig
  have raw:chartB P z (eAxis 0) (eAxis 0)=orig (U z) (D (eAxis 0)) (D (eAxis 0)):=
    actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings orig U z (eAxis 0) (eAxis 0)
  have paid:G z 0 0=(ε⁻¹)^2*chartB P z (eAxis 0) (eAxis 0):=by
    rw [←chartB_axes G z 0 0,raw]
    exact tay.2.2 (eAxis 0) (eAxis 0)
  have neg:chartB P z (eAxis 0) (eAxis 0)<0:=by
    by_contra! non
    rw [paid] at timelike
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) non)) timelike
  exact c30rTod2_an_actual_timelike_material_trajectory_remains_transverse_to_the_same_uncut_sharp_graph_clock_at_every_true_time
    N Qe w gap U C orb r t σ 0 (eAxis 0) reg same derive clk neg ws law

/-- The final roof is now identified without reselecting its approximating
sequence. The same height differential stays spacelike along every true
stationary time, so Rolle's theorem excludes a second bounded material
crossing anywhere on the measured fibre of this original spacetime event. -/
theorem c30rTod2_the_same_measured_timelike_positive_fibre_identifies_its_genuine_uncut_roof_on_the_whole_bounded_interval_without_a_second_filling_choice
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (w:Q→ℝ)(gap:∀p∈H.outside,c30rOriginalF H p<1)
    (X:E→M)(μ ν κ ε σ:ℝ)(y:Ω)(x:V)(orb:E→Q)(O:Opens E)(B h:ℝ):
    let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
    let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 0) μ ν κ ε y
    let r:=fun s:ℝ=>actualAxisRepack.symm (s,x)
    let q:=orb∘r
    let I:=Icc (-B) B
    (∀u∈O,X (f u)=(N.product (σ*axisRead 0 u,orb u)).val) →
    (∀v∈I,r v∈O ∧ ContMDiffAt STModel STModel ∞ X (f (r v)) ∧ IsUnit (G (r v)).det ∧ G (r v) 0 0<0) →
    ContinuousOn q I → h∈I → σ*h=w (q h) →
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ w →
    (∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)) →
    ∀v∈I,σ*v=w (q v)↔v=h:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro f G r q I event window qc hI own ws law
  let W:=fun v:ℝ=>w (q v)
  let D:=deriv W
  let U:=fun v:ℝ=>σ*v-W v
  have uc:ContinuousOn U I:=(continuous_const.mul continuous_id).continuousOn.sub
    (ws.continuous.comp_continuousOn qc)
  have rule(v:ℝ)(hv:v∈I):HasDerivAt U (σ-D v) v ∧ σ-D v≠0:=by
    obtain ⟨o,c,reg,neg⟩:=window v hv
    obtain ⟨e,der,nd⟩:=
      c30rTod2_the_actual_positive_zoom_time_column_transverses_the_same_uncut_sharp_height_on_its_entire_measured_stationary_time_window
        N Qe w gap X μ ν κ ε σ y x orb O v o event c reg neg ws (law (q v))
    have dh:HasDerivAt W e v:=der
    have cσ:HasDerivAt (fun x:ℝ=>σ*x) σ v:=by simpa only [id_eq,mul_one] using (hasDerivAt_id v).const_mul σ
    change HasDerivAt U (σ-deriv W v) v ∧ σ-deriv W v≠0
    rw [dh.deriv]
    exact ⟨cσ.sub dh,fun z=>nd (sub_eq_zero.mp z).symm⟩
  have notTwo(a b:ℝ)(aI:a∈I)(bI:b∈I)(ab:a<b)(al:σ*a=w (q a))(bl:σ*b=w (q b)):False:=by
    have subI:Icc a b⊆I:=fun x X=>⟨aI.1.trans X.1,X.2.trans bI.2⟩
    have z:U a=U b:=by change σ*a-w (q a)=σ*b-w (q b);rw [al,bl,sub_self,sub_self]
    obtain ⟨t,T,zero⟩:=exists_hasDerivAt_eq_zero ab (uc.mono subI) z
      (fun t ht=>(rule t (subI ⟨ht.1.le,ht.2.le⟩)).1)
    exact (rule t (subI ⟨T.1.le,T.2.le⟩)).2 zero
  intro v vi
  constructor
  · intro hit
    by_contra hv
    rcases lt_or_gt_of_ne hv with lower|upper
    · exact notTwo v h vi hI lower hit own
    · exact notTwo h v hI vi upper own hit
  · rintro rfl
    exact own

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_measured_timelike_positive_fibre_identifies_its_genuine_uncut_roof_on_the_whole_bounded_interval_without_a_second_filling_choice
