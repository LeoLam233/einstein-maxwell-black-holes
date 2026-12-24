import C30RTod5TheOriginalRawSharpTensorOccupiesItsOwnPositiveSideInEachPhysicalSwitchRoomR4
import integration_tod3.RestActualNativeSpacetimeTensorPull

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {J E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- This is the exact physical tensor used by the switch before the
interpolation, in the same signed native chart and original N.product.
Both signed pages are covered. It works at every transformation
parameter and in particular at the original level one. -/
theorem c30rTod5_the_actual_raw_switch_tensor_is_the_pullback_by_its_own_written_stationary_chart
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (native : letI:=H.actualOrbitChartedSpace;∀ p x,x∈(A.core p).source →
      x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val)
    (i : C30RTod5SignedFillIndex H J) (p : C30RBase H) (b : Bool) (x : ActualFillingDouble d) (s : ℝ) :
    let C := A.closedWrittenDoubleCover.repackNative L
    x∈(C.chart i).source→x∈(C.chart (.inl (b,p))).source→
    let W(z:SpaceTimeModel):M:=(D.product ((actualAxisRepack z).1,((C.chart i).symm (actualAxisRepack z).2).val.2.val)).val
    let y := C.chart i x
    c30rTod5RawFromOneActualOriginalHome D Q C i b p s y=
      restMassActualNativeSpacetimeTensorPull W (c30rGlobalSharpTensor Q s) (actualAxisRepack.symm (0,y)) :=by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  intro C Xi Xj W y
  let j:C30RTod5SignedFillIndex H J := .inl (b,p)
  let e:=extChartAt CutModel p
  let x₀:=actualAxisRepack.symm (0,y)
  let Φ:=C.trueTransition i j
  let F:=c30rTod5StationaryLiftOfOriginalSpatialChange Φ
  let U:=c30rSourceRoom D p
  let S₀:=actualFillingStationaryBlock (actualSpatialJacobian Φ y)
  have oldMem (a:ActualFillingDouble d)(v:a∈(C.chart j).source) :
      a.val.2.val∈e.source ∧ C.chart j a=e a.val.2.val :=by
    have v' : a∈(A.writtenDoubleChart (.inl (b,p))).source := by
      change a∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (b,p))).source at v
      rwa [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (b,p))] at v
    exact native p a.val.2 v'.1
  obtain ⟨gy,ey⟩:=C.true_transition_reads_the_same_point i j x Xi Xj
  have xy:(actualAxisRepack x₀).2=y:=by simp [x₀]
  have af:actualAxisRepack (F x₀)=(0,Φ y):=by
    unfold F c30rTod5StationaryLiftOfOriginalSpatialChange
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp [x₀]
  have fQ:c30rInsideSource H p (F x₀):=by
    change (actualAxisRepack (F x₀)).2∈e.target
    rw [af]
    change Φ y∈e.target
    rw [show Φ y=C.chart j x from ey,(oldMem x Xj).2]
    exact e.map_source (oldMem x Xj).1
  have fd:DifferentiableAt ℝ Φ (actualAxisRepack x₀).2 := by
    rw [xy]
    exact ((C.true_transition_smooth i j).contDiffAt
      ((C.true_transition_domain_open i j).mem_nhds gy)).differentiableAt (by simp)
  obtain ⟨Fd,JF⟩:=c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian Φ x₀ fd
  rw [xy] at JF
  have germ:W=ᶠ[𝓝 x₀](U∘F):=by
    have eo:IsOpen ((fun z:SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' C.trueTransitionDomain i j):=
      (C.true_transition_domain_open i j).preimage (continuous_snd.comp actualAxisRepack.continuous)
    have here:x₀∈(fun z:SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' C.trueTransitionDomain i j:=by
      change (actualAxisRepack x₀).2∈C.trueTransitionDomain i j
      rwa [xy]
    filter_upwards [eo.mem_nhds here] with z hz
    let v:=(actualAxisRepack z).2
    let a:ActualFillingDouble d:=(C.chart i).symm v
    have ha:a∈(C.chart j).source:=hz.2
    change (D.product ((actualAxisRepack z).1,a.val.2.val)).val=
      (D.product ((actualAxisRepack (F z)).1,e.symm (actualAxisRepack (F z)).2)).val
    change _=(D.product ((actualAxisRepack
      (actualAxisRepack.symm ((actualAxisRepack z).1,Φ v))).1,e.symm (actualAxisRepack
      (actualAxisRepack.symm ((actualAxisRepack z).1,Φ v))).2)).val
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have rr:Φ v=e a.val.2.val:=(oldMem a ha).2
    rw [rr,e.left_inv (oldMem a ha).1]
  have vd:MDifferentiableAt STModel STModel U (F x₀):=
    (c30rSourceRoomSmooth D p (F x₀) fQ).mdifferentiableAt (by simp)
  have der:=germ.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp x₀ vd Fd.mdifferentiableAt,mfderiv_eq_fderiv] at der
  let g:=c30rGlobalSharpTensor Q s (U (F x₀))
  let vd₀:=mfderiv STModel STModel U (F x₀)
  let wd₀:=mfderiv STModel STModel W x₀
  have cols(k:Ix4):wd₀ (eAxis k)=∑ a:Ix4,S₀ a k • vd₀ (eAxis a):=by
    have t:wd₀ (eAxis k)=vd₀ (fderiv ℝ F x₀ (eAxis k)):=DFunLike.congr_fun der (eAxis k)
    let u:=fderiv ℝ F x₀ (eAxis k)
    rw [t]
    calc
      vd₀ u = vd₀ (∑ a:Ix4,u a • eAxis a) := congrArg vd₀ (sum_smul_eAxis u).symm
      _ = ∑ a:Ix4,vd₀ (u a • eAxis a) := map_sum vd₀ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        have vol : S₀ a k=u a := by
          change actualFillingStationaryBlock (actualSpatialJacobian Φ y) a k=u a
          rw [←JF,actual_axis_jacobian F x₀ Fd]
        exact (vd₀.map_smul (u a) (eAxis a)).trans (congrArg (fun c:ℝ=>c • vd₀ (eAxis a)) vol.symm)
  have phi:F x₀=actualAxisRepack.symm (0,Φ y):=(congrArg actualAxisRepack.symm af |> fun h=>by simpa only [ContinuousLinearEquiv.symm_apply_apply] using h)
  have gn(a b:Ix4):c30rGSharpFromOriginal D Q p s (F x₀) a b=g (vd₀ (eAxis a)) (vd₀ (eAxis b)):=
    c30rEveryChartReadsSameSharpGlobalTensor D Q p s (F x₀) fQ a b
  ext k l
  change (S₀.transpose*c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (0,Φ y))*S₀) k l=
    c30rGlobalSharpTensor Q s (W x₀) (wd₀ (eAxis k)) (wd₀ (eAxis l))
  rw [←phi,germ.eq_of_nhds]
  change _=g (wd₀ (eAxis k)) (wd₀ (eAxis l))
  rw [cols k,cols l]
  symm
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    gn,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_raw_switch_tensor_is_the_pullback_by_its_own_written_stationary_chart
