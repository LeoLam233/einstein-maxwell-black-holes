import C30RTod5TheTrueComparisonClockFutureTestOnItsPhysicalEventsReadsStrictPressureAndOrientationInItsOwnFixedRetainedNativeFrameR3
import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RSeatHorizontalNativeSmoothData

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

theorem c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room
    (N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
    (read:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (p:C30RBase H)(z:SpaceTimeModel):
    T (c30rSourceRoom N p z)=axisRead (0:Ix4) z:=by
  letI:=H.actualOrbitChartedSpace
  let e:=extChartAt CutModel p
  let q:=N.product ((actualAxisRepack z).1,e.symm (actualAxisRepack z).2)
  have h: (N.product.symm q).1=(actualAxisRepack z).1:=congrArg Prod.fst (N.product.symm_apply_apply _)
  rw [read q] at h
  exact h

set_option maxHeartbeats 0 in
/-- The ambient reserve may use any true original comparison
clock. The only restriction on the receiving room is that its
physical events stay in the real temporality region of that clock.
All metric slots in the old parameter come directly from the
same native stationary product, independently of a later fill. -/
theorem c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(B:Set M)(Bo:IsOpen B)(σ:M→ℝ)
    (ss:ContMDiffOn STModel RModel ∞ σ B)
    (future:∀x∈B,∀v:TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel σ x v)):
    let X:=c30rSourceRoom N p
    let V:={z:SpaceTimeModel|c30rInsideSource H p z ∧ X z∈B}
    let G:=c30rGSharpFromOriginal N Qe p 1
    let θ:=σ∘X
    IsOpen V ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) V) ∧ ContDiffOn ℝ ∞ θ V ∧
    (∀z∈V,IsUnit (G z).det ∧ (G z).transpose=G z ∧ 0<graphActualClockSquare G θ z) ∧
    ∀z∈V,∀w:SpaceTimeModel,FutureCausal H.g H.timeDirection (X z) (mfderiv STModel STModel X z w)→
      0<fderiv ℝ θ z w:=by
  intro X V G θ
  let U:={z:SpaceTimeModel|c30rInsideSource H p z}
  have Uo:IsOpen U:=c30rInsideSourceOpen H p
  have Xs:ContMDiffOn STModel STModel ∞ X U:=fun z hz=>(c30rSourceRoomSmooth N p z hz).contMDiffWithinAt
  have Vo:IsOpen V:=Xs.continuousOn.isOpen_inter_preimage Uo Bo
  have E:EqOn G (c30rSourceMetric N p) U:=by
    intro z Z
    ext i j
    exact (c30rEveryChartReadsSameSharpGlobalTensor N Qe p 1 z Z i j).trans
      (by rw [c30rSharpIdentityAtOriginalParameter];rfl)
  have sG(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) V:=
    ((rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor X H.g H.g_smooth U Uo Xs i j).congr
      (fun z hz=>congrArg (fun K:Matrix Ix4 Ix4 ℝ=>K i j) (E hz))).mono inter_subset_left
  have Xr:ContMDiffOn STModel STModel ∞ X V:=Xs.mono inter_subset_left
  have st:ContDiffOn ℝ ∞ θ V:=contMDiffOn_iff_contDiffOn.mp (ss.comp Xr (fun _ hz=>hz.2))
  have prices(z:SpaceTimeModel)(Z:z∈V):
      (IsUnit (G z).det ∧ (G z).transpose=G z ∧ 0<graphActualClockSquare G θ z) ∧
      ∀w:SpaceTimeModel,FutureCausal H.g H.timeDirection (X z) (mfderiv STModel STModel X z w)→
        0<fderiv ℝ θ z w:=by
    have xr:MDifferentiableAt STModel STModel X z:=
      (Xs.contMDiffAt (Uo.mem_nhds Z.1)).mdifferentiableAt (by simp)
    have sr:MDifferentiableAt STModel RModel σ (X z):=
      (ss.contMDiffAt (Bo.mem_nhds Z.2)).mdifferentiableAt (by simp)
    obtain ⟨J,Jr⟩:=c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph N p z Z.1
    have bj:Function.Bijective (mfderiv STModel STModel X z):=by
      change Function.Bijective (mfderiv STModel STModel (c30rSourceRoom N p) z)
      rw [←Jr];exact J.bijective
    have U1:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
    obtain ⟨det,sym,_⟩:=c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph N Qe p 1 U1 z Z.1 (Or.inl rfl)
    have M(u v:SpaceTimeModel):chartB G z u v=
        H.g (X z) (mfderiv STModel STModel X z u) (mfderiv STModel STModel X z v):=by
      let a:=c30rTrueSharpChartAllTangentRead N Qe p 1 z Z.1 u v
      rw [c30rSharpIdentityAtOriginalParameter] at a
      exact a
    have un:IsUnit (G z).det:=isUnit_iff_ne_zero.mpr (ne_of_lt det)
    obtain ⟨P,R⟩:=c30rTod5_the_actual_temporal_comparison_clock_on_the_unchanged_spacetime_has_the_same_positive_native_graph_pressure_and_future_differential
      (H:=H) X z G θ σ xr sr bj (EventuallyEq.rfl) un sym M (future (X z) Z.2)
    exact ⟨⟨un,sym,P⟩,R⟩
  exact ⟨Vo,sG,st,fun z Z=>(prices z Z).1,fun z Z=>(prices z Z).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room
#print axioms EMClassification.Tod4.c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
