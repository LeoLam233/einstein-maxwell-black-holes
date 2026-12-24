import C30RTod5TheOriginalEndClockAndKillingNormHaveTheirOwnExactOrbitScalarReadsR2
import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.Recovery
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "E" => SpaceTimeModel
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The true inverse original clock at an orbit is the invariant
dual square read in any actual four-dimensional native writer of that
very event. The angular and radial columns need not preserve a single
stationary coordinate. In particular the physical all-time end
estimates transfer without replacing the clock by a Jacobi lapse. -/
theorem c30rTod5_the_original_matched_clock_inverse_is_the_full_dual_square_of_that_same_clock_in_each_actual_end_writer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (clock:M→ℝ)(time:∀t q,clock (N.product (t,q)).val=t)
    (q:Q)(t:ℝ)(X:E→M)(z:E)(same:X z=(N.product (t,q)).val)
    (ts:ContMDiffAt STModel RModel ∞ clock (X z))
    (nd:IsUnit (restMassActualNativeSpacetimeTensorPull X H.g z).det):
    MDifferentiableAt STModel STModel X z ∧ c30rTod5OriginalTrueOrbitInverseClock N q=
      c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull X H.g z)
        (fun i=>chartPartial (clock∘X) z i):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  let y:=c30rTod5OriginalLiftAt H q q t
  let F:=c30rSourceRoom N q
  obtain ⟨ys,Fread,br⟩:=c30rTod5_the_original_matched_end_clock_prices_are_real_orbit_scalars_in_all_original_rooms
    N Qe q q t (mem_extChartAt_source q)
  let B:=c30rSourceMetric N q y
  let G:=restMassActualNativeSpacetimeTensorPull X H.g z
  have xd:MDifferentiableAt STModel STModel X z:=by
    by_contra h
    have gZ:G=0:=by
      ext i j
      change H.g (X z) (mfderiv STModel STModel X z (eAxis i)) (mfderiv STModel STModel X z (eAxis j))=0
      simp [mfderiv_zero_of_not_mdifferentiableAt h]
    exact (isUnit_iff_ne_zero.mp nd) (by change G.det=0; simp [gZ])
  refine ⟨xd,?_⟩
  have sameX:X z=F y:=same.trans Fread.symm
  have tm : ContMDiffAt STModel RModel ∞ clock (F y):=sameX ▸ ts
  obtain ⟨K,Kread⟩:=c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph N q y ys
  let P:E→L[ℝ]E:=K.symm.toContinuousLinearMap.comp (mfderiv STModel STModel X z)
  let J:Matrix Ix4 Ix4 ℝ:=fun i j=>P (eAxis j) i
  have PX(u:E):K (P u)=mfderiv STModel STModel X z u:=K.apply_symm_apply _
  have Ftime:clock∘F=(fun z:E=>axisRead 0 z):=by
    funext v
    change clock (N.product ((actualAxisRepack v).1,_)).val=axisRead 0 v
    rw [time] <;> rfl
  have FR : (mfderiv STModel RModel clock (F y)).comp K.toContinuousLinearMap = axisRead 0:=by
    rw [Kread,←mfderiv_comp y (tm.mdifferentiableAt (by simp))
      ((c30rSourceRoomSmooth N q y ys).mdifferentiableAt (by simp)),Ftime,mfderiv_eq_fderiv]
    exact (axisRead 0).hasFDerivAt.fderiv
  let Cx:E→L[ℝ]ℝ:=mfderiv STModel RModel clock (X z)
  let Cf:E→L[ℝ]ℝ:=mfderiv STModel RModel clock (F y)
  have CE:Cx=Cf:=by
    change (mfderiv STModel RModel clock (X z):E→L[ℝ]ℝ)=mfderiv STModel RModel clock (F y)
    exact congrArg (fun m:M => (show E→L[ℝ]ℝ from mfderiv STModel RModel clock m)) sameX
  have row(i:Ix4):chartPartial (clock∘X) z i = J 0 i:=by
    calc
      _=mfderiv STModel RModel (clock∘X) z (eAxis i):=by
        change fderiv ℝ (clock∘X) z (eAxis i)=_
        rw [mfderiv_eq_fderiv] <;> rfl
      _=Cx (mfderiv STModel STModel X z (eAxis i)):=
        mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=RModel) z (ts.mdifferentiableAt (by simp)) xd (eAxis i)
      _=Cf (K (P (eAxis i))):=congrArg₂ (fun (L:E→L[ℝ]ℝ) (v:E)=>L v) CE (PX (eAxis i)).symm
      _=J 0 i:=DFunLike.congr_fun FR (P (eAxis i))
  have ein:J.transpose *ᵥ stationTime=(fun i=>chartPartial (clock∘X) z i):=by
    funext i
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,stationTime,
      Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,if_false,mul_zero,mul_one,
      Finset.sum_const_zero,add_zero] using (row i).symm
  have old:c30rGSharpFromOriginal N Qe q 1 y=B:=by
    ext i j
    rw [c30rEveryChartReadsSameSharpGlobalTensor N Qe q 1 y ys i j,c30rSharpIdentityAtOriginalParameter]
    rfl
  have bil(u v:E):chartB (fun _=>B) y u v=H.g (F y) (K u) (K v):=by
    calc
      _=chartB (c30rGSharpFromOriginal N Qe q 1) y u v:=by simp only [chartB_eval,old]
      _=_:=by rw [c30rTrueSharpChartAllTangentRead N Qe q 1 y ys,c30rSharpIdentityAtOriginalParameter,←Kread] <;> rfl
  have gram:G=J.transpose*B*J:=by
    ext i j
    calc
      G i j=H.g (X z) (mfderiv STModel STModel X z (eAxis i)) (mfderiv STModel STModel X z (eAxis j)):=rfl
      _=H.g (X z) (K (P (eAxis i))) (K (P (eAxis j))):=
        congrArg₂ (fun (u v:E)=>H.g (X z) u v) (PX (eAxis i)).symm (PX (eAxis j)).symm
      _=H.g (F y) (K (P (eAxis i))) (K (P (eAxis j))):=
        congrArg (fun m=>H.g m (K (P (eAxis i))) (K (P (eAxis j)))) sameX
      _=chartB (fun _=>B) y (P (eAxis i)) (P (eAxis j)):=(bil _ _).symm
      _=(J.transpose*(B*J)) i j:=by
        simp only [chartB_eval,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,J]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _=(J.transpose*B*J) i j:=by rw [Matrix.mul_assoc]
  have gUnit:IsUnit G.det:=nd
  have jUnit:IsUnit J.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply (isUnit_iff_ne_zero.mp gUnit)
    rw [gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,mul_zero]
  have bUnit:IsUnit B.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply (isUnit_iff_ne_zero.mp gUnit)
    rw [gram,Matrix.det_mul,Matrix.det_mul,h,mul_zero,zero_mul]
  have paint:=c30rTod5_the_true_physical_scaled_chart_preserves_its_original_dual_clock_square B G J stationTime bUnit gUnit jUnit gram
  have bTime:c30rTod5ActualClockDualSquare B stationTime=(B⁻¹) 0 0:=by
    unfold c30rTod5ActualClockDualSquare frameTwoEval
    simp only [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,if_false,
      zero_mul,mul_zero,one_mul,mul_one,Finset.sum_const_zero,add_zero]
  rw [bTime,ein] at paint
  exact br.symm.trans paint

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_matched_clock_inverse_is_the_full_dual_square_of_that_same_clock_in_each_actual_end_writer
