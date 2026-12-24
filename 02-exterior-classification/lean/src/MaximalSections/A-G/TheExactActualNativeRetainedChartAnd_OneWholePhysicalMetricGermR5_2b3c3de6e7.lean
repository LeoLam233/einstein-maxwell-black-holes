import C30RTod5EveryTrueRetainedOuterPointHasTheWholeCanonicalSharpCartesianTensorInItsSameOriginalTimeAndHarmonicInverse
import C30RTod5TheActualLocalInverseOfTheSamePhysicalWrittenIsometryPreservesItsCompleteMetricGermR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- The harmonic receiver of the actual retained page is a genuine
isometry on a full four-dimensional germ. In this new chart the
height will still be the same native compact solution. Stationarity
permits the physical coefficients to be read at zero time, but
the whole comparison law is identified at every real time. -/
theorem c30rTod5_the_same_actual_retained_native_room_reaches_its_literal_harmonic_field_by_one_true_stationary_isometry_in_any_common_metric_units
    {M S D:Type*}[TopologicalSpace M][TopologicalSpace S][TopologicalSpace D]
    [ChartedSpace E M][ChartedSpace V S][ChartedSpace V D]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][IsManifold CutModel ∞ D]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(T:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) D)(k:OpenPartialHomeomorph (C30RBase H) V)
    (p:C30RBase H)(s unitScale:ℝ)(U:Set V)(Uo:IsOpen U):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=A.chart (P p)
    let e:=extChartAt CutModel p
    let q:=fun y:V=>P.symm (a.symm y)
    let f:=k∘q
    let F:=c30rTod5StationaryLiftOfOriginalSpatialChange f
    let proj:=fun z:E=>(actualAxisRepack z).2
    let X:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let G:=fun z:E=>unitScale • (T.nativeSharp s).metricAt 0 (P p) z
    let B:=fun z:E=>unitScale • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 (proj z))
    (∀y∈U,y∈a.target ∧ a.symm y∈P.target ∧ q y∈e.source ∧ q y∈k.source) →
    (∀r∈P.source,r∈e.source→a (P r)=e r ∧ ∀t:ℝ,
      (T.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e r))=
        c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e r))) →
    ContMDiffOn CutModel CutModel ∞ k k.source →
    ContMDiffOn CutModel CutModel ∞ k.symm k.target →
    ContMDiffOn CutModel CutModel ∞ q U →
    ContDiffOn ℝ ∞ F (proj⁻¹' U) ∧
    ∀z∈proj⁻¹' U,WrittenIsometryAt G B F z:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a e q f F proj X G B good kept kS ki qS
  let L:=proj⁻¹' U
  have projS:ContDiff ℝ ∞ proj:=contDiff_snd.comp actualAxisRepack.contDiff
  have Lo:IsOpen L:=Uo.preimage projS.continuous
  have fs:ContDiffOn ℝ ∞ f U:=contMDiffOn_iff_contDiffOn.mp
    (kS.comp qS (fun y hy=>(good y hy).2.2.2))
  have Fs:ContDiffOn ℝ ∞ F L:=by
    change ContDiffOn ℝ ∞ (fun z:E=>actualAxisRepack.symm ((actualAxisRepack z).1,f (proj z))) L
    exact actualAxisRepack.symm.contDiff.comp_contDiffOn
      ((contDiff_fst.comp actualAxisRepack.contDiff).contDiffOn.prodMk
        (fs.comp projS.contDiffOn (show MapsTo proj L U from fun _ h=>h)))
  have each (z:E)(zo:z∈L)(u v:E):immersionMetric B F z u v=chartB G z u v:=by
    let y:=proj z
    let Z:=actualAxisRepack.symm (0,y)
    let X₀:=fun w:E=>(N.product ((actualAxisRepack w).1,q (proj w))).val
    let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y))
    have yu:y∈U:=zo
    obtain ⟨ay,Py,ey,ky⟩:=good y yu
    have qP:q y∈P.source:=P.map_target Py
    have eq:e (q y)=y:=by
      rw [←(kept (q y) qP ey).1]
      change a (P (P.symm (a.symm y)))=y
      rw [P.right_inv Py,a.right_inv ay]
    have into : c30rInsideSource H p Z := by
      change (actualAxisRepack Z).2∈e.target
      rw [actualAxisRepack.apply_symm_apply,←eq]
      exact e.map_source ey
    have read : X₀=ᶠ[𝓝 Z]c30rSourceRoom N p:=by
      have ZU:Z∈L:=by
        change (actualAxisRepack Z).2∈U
        rw [actualAxisRepack.apply_symm_apply]
        exact yu
      filter_upwards [Lo.eventually_mem ZU] with w hw
      let t:=proj w
      have pr:t∈U:=hw
      obtain ⟨aT,Pt,et,_⟩:=good t pr
      have read : e (q t)=t:=by
        rw [←(kept (q t) (P.map_target Pt) et).1]
        change a (P (P.symm (a.symm t)))=t
        rw [P.right_inv Pt,a.right_inv aT]
      change (N.product ((actualAxisRepack w).1,q t)).val=
        (N.product ((actualAxisRepack w).1,e.symm t)).val
      have recovered:e.symm t=q t:=(congrArg e.symm read).symm.trans (e.left_inv et)
      rw [recovered]
    have vt : (T.nativeSharp s).metricAt 0 (P p) z=
        (T.nativeSharp s).metricAt 0 (P p) Z:=by
      unfold ActualFillingNativeADMAtlas.metricAt
      rw [show actualAxisRepack Z=(0,y) from actualAxisRepack.apply_symm_apply _]
    have raw:(T.nativeSharp s).metricAt 0 (P p) Z=
        restMassActualNativeSpacetimeTensorPull X₀ (c30rGlobalSharpTensor Qe s) Z:=by
      have m: (T.nativeSharp s).metricAt 0 (P p) Z=c30rGSharpFromOriginal N Qe p s Z:=by
        change (T.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (0,y))=_
        simpa only [eq,Z] using (kept (q y) qP ey).2 0
      rw [m]
      ext i j
      have ax:=c30rEveryChartReadsSameSharpGlobalTensor N Qe p s Z into i j
      change c30rGSharpFromOriginal N Qe p s Z i j=
        c30rGlobalSharpTensor Qe s (X₀ Z) (mfderiv STModel STModel X₀ Z (eAxis i))
          (mfderiv STModel STModel X₀ Z (eAxis j))
      rw [read.eq_of_nhds,read.mfderiv_eq (I:=STModel) (I':=STModel)]
      exact ax
    have Df:DifferentiableAt ℝ f y:=(fs.contDiffAt (Uo.mem_nhds yu)).differentiableAt (by simp)
    obtain ⟨DF,jac⟩:=c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian f z Df
    have covar := c30rTod5_two_exact_original_stationary_writers_read_the_current_sharp_tensor_under_their_genuine_cartesian_differential
      N Qe s k q y U Uo yu (fun r hr=>(good r hr).2.2.2) ki Df
    have FT:proj (F z)=f y:=by
      change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,f y))).2=_
      rw [actualAxisRepack.apply_symm_apply]
    have jj:actualChartJacobian F z=J:=jac
    have CJ:J=fluxTransferMatrix (fderiv ℝ F z):=by
      rw [←jj]
      ext i j
      exact (actual_axis_jacobian F z DF i j).trans (fluxTransferMatrix_apply _ _ _).symm
    have mat:G z=J.transpose*B (F z)*J:=by
      change unitScale • (T.nativeSharp s).metricAt 0 (P p) z=
        J.transpose*(unitScale • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
          (restTimeWrittenSlice 0 (proj (F z))))*J
      rw [vt,raw,covar,FT,Matrix.mul_smul,Matrix.smul_mul]
    have align (G:Cov2)(z u v:E):chartB G z u v=actualFillingPair4 (G z) v u:=by
      rw [chartB_eval]
      unfold actualFillingPair4
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change chartB B (F z) (fderiv ℝ F z u) (fderiv ℝ F z v)=chartB G z u v
    have act (L:E→L[ℝ]E)(w:E):actualFillingHeightMatrixApply (fluxTransferMatrix L) w=L w:=by
      have basis:(∑ j:Ix4,w j • eAxis j)=w:=by
        apply PiLp.ext
        intro i
        change axisRead i (∑ j:Ix4,w j • eAxis j)=axisRead i w
        simp [axisRead,eAxis,map_sum,map_smul,smul_eq_mul,mul_ite,eq_comm]
      apply PiLp.ext
      intro i
      change (fluxTransferMatrix L *ᵥ fun j=>w j) i=L w i
      have e:=congrArg (fun x:E=>(L x) i) basis
      rw [show L (∑ j:Ix4,w j • eAxis j) = ∑ j:Ix4,w j • L (eAxis j) by
        rw [map_sum]; simp only [map_smul]] at e
      simpa [Matrix.mulVec,dotProduct,fluxTransferMatrix_apply,axisRead,PiLp.proj_apply,
        mul_comm] using e
    rw [align,align,mat,actualFilling_matrix_pair_same_congruence,CJ,act,act]
  exact ⟨Fs,fun z Z=>⟨(Fs.contDiffAt (Lo.mem_nhds Z)).of_le (by simp),
    (Lo.eventually_mem Z).mono (fun y Y=>each y Y)⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_retained_native_room_reaches_its_literal_harmonic_field_by_one_true_stationary_isometry_in_any_common_metric_units
