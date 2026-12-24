import C30RTod5TheActualTwoWaySharpFillingPathsPayTheSameNormalizedGraphHeightWithoutOldTemporalityR3
import C30RTod5TheActualTemporalJoinBandsPayBothRadialFutureDirectionsFromTheirOwnTrueColumnsR4
import C30RTod5TheOriginalFillingADMPathFieldsComeFromItsOwnCenteredPhysicalMetricR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The sign on the actual normalized future column of a sharp path
is the sign of its original affine time at the genuinely temporal
old endpoint. The Killing line itself need not be timelike. -/
theorem c30rTod5_the_same_future_tangent_has_positive_old_time_rate_from_the_actual_temporal_inverse_clock
    (G:Cov2)(z U V:SpaceTimeModel)(D:IsUnit (G z).det)(sy:(G z).transpose=G z)
    (J:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (isom:∀a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (clk:((G z)⁻¹) 0 0<0)(v₀:V 0=1)
    (uu:chartB G z U U<0)(vv:chartB G z V V<0)(uv:chartB G z U V<0):
    0<U 0:=by
  let W:=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z))
  have eval (a:SpaceTimeModel):chartB G z a W=a 0/((G z)⁻¹) 0 0:=
    c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z D clk.ne a
  have w₀:W 0=1:=(c30rLead14_actualAxisRepack_symm_reads_all_slots (1,c30rTod5ActualUnitTimeSpatialColumn (G z))).1
  have ww:chartB G z W W<0:=by rw [eval,w₀];exact div_neg_of_pos_of_neg zero_lt_one clk
  have vw:chartB G z V W<0:=by rw [eval,v₀];exact div_neg_of_pos_of_neg zero_lt_one clk
  have wv:chartB G z W V<0:=by
    have E:=c30rLead14_written_symm_of_same_matrix G z W V
      (fun a b=>(congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B a b) sy).symm)
    exact E.trans_lt vw
  have uw:chartB G z U W<0:=by
    rw [isom] at uu vv uv ww wv ⊢
    exact c30rTod5_written_genuine_same_future_pair_has_negative_contraction _ _ _ uu ww vv uv wv
  rw [eval] at uw
  simpa only [zero_mul] using (div_lt_iff_of_neg clk).mp uw

variable {B:Type*}[TopologicalSpace B][T2Space B][ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B][PreconnectedSpace B]

set_option maxHeartbeats 0 in
/-- No path is chosen again. Each native interior chart of the very same
curve gives its original manifold derivative, and the old ADM pair
is the actual value on those columns. -/
theorem c30rTod5_the_same_native_sharp_path_at_one_is_its_actual_intrinsic_old_ADM_path_with_no_readjustment_of_its_curve
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (C:C30RTod5PhysicalFutureAffineColumn A F 1)(D:ActualFillingNativeADMAtlas A)
    (he:∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq:∀p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (time:∀p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
    (lor:∀p y,y∈(A.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀u v,actualFillingPair4 (F.G 1 p y) u v=graphMinkowskiPair (J u) (J v))
    (physical:∀p x,x∈(A.chart p).source→∀U V:ℝ×SpaceModel,
      let J:=mfderiv CutModel 𝓘(ℝ,SpaceModel) (A.chart p) x
      let a:=c30rTod5ActualIntrinsicOldADMLapse A D x
      let h:=c30rTod5ActualIntrinsicOldADMSpatialMetric A D x
      let Z:=c30rTod5ActualIntrinsicOldADMShift A D x
      filledADMShiftPair a h Z 1 U V=chartB ((F.nativeSharp 1).metricAt 0 p)
        (actualFillingNativeADMRead p (A.chart p x))
        (actualAxisRepack.symm (U.1,J U.2)) (actualAxisRepack.symm (V.1,J V.2)))
    {a b:ℝ×B}(path:C30RTod5SharpFilledTimedPathPiece A F 1 C a b):
    actualFillingOriginalSplitPiece (c30rTod5ActualIntrinsicOldADMLapse A D)
      (c30rTod5ActualIntrinsicOldADMSpatialMetric A D) (c30rTod5ActualIntrinsicOldADMShift A D) 1 a b:=by
  let τ:=Prod.fst∘path.c
  let x:=Prod.snd∘path.c
  refine ⟨τ,x,path.first,path.last,continuous_fst.comp_continuousOn path.continuity,
    continuous_snd.comp_continuousOn path.continuity,?_⟩
  intro r hr
  obtain ⟨p,ps,td,fd,neg,future⟩:=path.native r hr
  let e:=A.chart p
  let y:=e (x r)
  let f:=e∘x
  have Ys:y∈e.target:=e.map_source ps
  have ed:MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) e (x r):=
    ((hq p).contMDiffAt (e.open_source.mem_nhds ps)).mdifferentiableAt (by simp)
  have bd:MDifferentiableAt 𝓘(ℝ,SpaceModel) CutModel e.symm (f r):=
    ((he p).contMDiffAt (e.open_target.mem_nhds Ys)).mdifferentiableAt (by simp)
  have xc:ContinuousAt x r:=(continuous_snd.comp_continuousOn path.continuity).continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  have eq:e.symm∘f=ᶠ[𝓝 r]x:=by
    filter_upwards [xc (e.open_source.mem_nhds ps)] with t T
    exact e.left_inv T
  have xd:MDifferentiableAt RModel CutModel x r:=
    (bd.comp r (mdifferentiableAt_iff_differentiableAt.mpr fd)).congr_of_eventuallyEq eq.symm
  have vel:mfderiv CutModel 𝓘(ℝ,SpaceModel) e (x r) (mfderiv RModel CutModel x r (1:ℝ))=
      fderiv ℝ f r 1:=by
    calc
      _ = ((mfderiv CutModel 𝓘(ℝ,SpaceModel) e (x r)).comp (mfderiv RModel CutModel x r)) (1:ℝ) := rfl
      _ = mfderiv RModel 𝓘(ℝ,SpaceModel) f r (1:ℝ) :=
        congrArg (fun J:ℝ→L[ℝ]SpaceModel=>J 1) (mfderiv_comp r ed xd).symm
      _ = _ := by rw [mfderiv_eq_fderiv];rfl
  let G:=(F.nativeSharp 1).metricAt 0 p
  let z:=actualFillingNativeADMRead p y
  let U:=actualAxisRepack.symm (deriv τ r,(fderiv ℝ f r) 1)
  let V:=actualAxisRepack.symm ((1:ℝ),C.v p y)
  have same:G z=F.G 1 p y:=F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y
  have sy:(G z).transpose=G z:=same.symm ▸ F.symmetric 1 p y Ys
  have nd:IsUnit (G z).det:=isUnit_iff_ne_zero.mpr (ne_of_lt (same.symm ▸ F.negative 1 p y Ys))
  obtain ⟨L,frame⟩:=lor p y Ys
  have iso(a b:SpaceTimeModel):chartB G z a b=graphMinkowskiPair (L a) (L b):=
    ((c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b sy).symm.trans
      (same.symm ▸ frame a b))
  have atOne:0<U 0:=c30rTod5_the_same_future_tangent_has_positive_old_time_rate_from_the_actual_temporal_inverse_clock
    G z U V nd sy L iso (same.symm ▸ time p y Ys)
      (c30rLead14_actualAxisRepack_symm_reads_all_slots (1,C.v p y)).1
      neg (C.actualTimelike p y Ys) future
  refine ⟨td,xd,(c30rLead14_actualAxisRepack_symm_reads_all_slots (deriv τ r,(fderiv ℝ f r) 1)).1 ▸ atOne,?_⟩
  have read:=physical p (x r) ps
    (deriv τ r,mfderiv RModel CutModel x r (1:ℝ)) (deriv τ r,mfderiv RModel CutModel x r (1:ℝ))
  let H:=c30rTod5ActualIntrinsicOldADMLapse A D (x r)
  let h:=c30rTod5ActualIntrinsicOldADMSpatialMetric A D (x r)
  let S:=c30rTod5ActualIntrinsicOldADMShift A D (x r)
  let v:ℝ×SpaceModel:=(deriv τ r,mfderiv RModel CutModel x r (1:ℝ))
  change filledADMShiftPair H h S 1 v v = chartB G z
    (actualAxisRepack.symm (deriv τ r,mfderiv CutModel 𝓘(ℝ,SpaceModel) e (x r) (mfderiv RModel CutModel x r (1:ℝ))))
    (actualAxisRepack.symm (deriv τ r,mfderiv CutModel 𝓘(ℝ,SpaceModel) e (x r) (mfderiv RModel CutModel x r (1:ℝ)))) at read
  rw [vel] at read
  exact read.trans_lt neg

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_future_tangent_has_positive_old_time_rate_from_the_actual_temporal_inverse_clock
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_sharp_path_at_one_is_its_actual_intrinsic_old_ADM_path_with_no_readjustment_of_its_curve
