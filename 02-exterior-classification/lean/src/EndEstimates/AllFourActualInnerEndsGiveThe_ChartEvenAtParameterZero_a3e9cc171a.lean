import C30RTod5TheSameOriginalNormalizedOrbitClockReadsItsRealInverseSquareInEveryTrueFourDimensionalEndWriterR4
import C30RSeatEndsEveryDeepPointOfTheOriginalPositiveGravityCountedTimeZeroMapAndItsEntireActualOrbitCarryTheUniformInverseClockPriceOfTheSameCanonicalFamily
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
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

/-- The unscaled stationary time of the same orbit has the same inverse
entry in every genuinely invertible writing of its own physical metric,
for the chosen sharp parameter itself (not just the old metric). -/
theorem c30rTod6_the_actual_sharp_inverse_of_the_original_stationary_clock_at_any_true_event_reads_exactly_its_native_covector_in_every_regular_physical_writer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (clock:M→ℝ)(time:∀t q,clock (N.product (t,q)).val=t)
    (p q:Q)(t s:ℝ)(X:E→M)(z:E)(same:X z=(N.product (t,q)).val)
    (ts:ContMDiffAt STModel RModel ∞ clock (X z))
    (nd:IsUnit (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z).det):
    letI:=H.actualOrbitChartedSpace
    q∈(extChartAt CutModel p).source→MDifferentiableAt STModel STModel X z ∧
      ((c30rGSharpFromOriginal N Qe p s (c30rTod5OriginalLiftAt H p q t))⁻¹) 0 0 =
      c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z)
        (fun i=>chartPartial (clock∘X) z i):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro qp
  let y:=c30rTod5OriginalLiftAt H p q t
  let F:=c30rSourceRoom N p
  obtain ⟨ys,Fread,_⟩:=c30rTod5_the_original_matched_end_clock_prices_are_real_orbit_scalars_in_all_original_rooms
    N Qe p q t qp
  let tensor:=c30rGlobalSharpTensor Qe s
  let B:=c30rGSharpFromOriginal N Qe p s y
  let G:=restMassActualNativeSpacetimeTensorPull X tensor z
  have xd:MDifferentiableAt STModel STModel X z:=by
    by_contra h
    have gZ:G=0:=by
      ext i j
      change tensor (X z) (mfderiv STModel STModel X z (eAxis i)) (mfderiv STModel STModel X z (eAxis j))=0
      simp [mfderiv_zero_of_not_mdifferentiableAt h]
    exact (isUnit_iff_ne_zero.mp nd) (by change G.det=0; simp [gZ])
  refine ⟨xd,?_⟩
  have sameX:X z=F y:=same.trans Fread.symm
  have tm : ContMDiffAt STModel RModel ∞ clock (F y):=sameX ▸ ts
  obtain ⟨K,Kread⟩:=c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph N p y ys
  let P:E→L[ℝ]E:=K.symm.toContinuousLinearMap.comp (mfderiv STModel STModel X z)
  let J:Matrix Ix4 Ix4 ℝ:=fun i j=>P (eAxis j) i
  have PX(u:E):K (P u)=mfderiv STModel STModel X z u:=K.apply_symm_apply _
  have Ftime:clock∘F=(fun z:E=>axisRead 0 z):=by
    funext v
    change clock (N.product ((actualAxisRepack v).1,_)).val=axisRead 0 v
    rw [time] <;> rfl
  have FR : (mfderiv STModel RModel clock (F y)).comp K.toContinuousLinearMap = axisRead 0:=by
    rw [Kread,←mfderiv_comp y (tm.mdifferentiableAt (by simp))
      ((c30rSourceRoomSmooth N p y ys).mdifferentiableAt (by simp)),Ftime,mfderiv_eq_fderiv]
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
  have bil(u v:E):chartB (fun _=>B) y u v=tensor (F y) (K u) (K v):=by
    change chartB (c30rGSharpFromOriginal N Qe p s) y u v=_
    rw [c30rTrueSharpChartAllTangentRead N Qe p s y ys,←Kread]
    rfl
  have gram:G=J.transpose*B*J:=by
    ext i j
    calc
      G i j=tensor (X z) (mfderiv STModel STModel X z (eAxis i)) (mfderiv STModel STModel X z (eAxis j)):=rfl
      _=tensor (X z) (K (P (eAxis i))) (K (P (eAxis j))):=
        congrArg₂ (fun (u v:E)=>tensor (X z) u v) (PX (eAxis i)).symm (PX (eAxis j)).symm
      _=tensor (F y) (K (P (eAxis i))) (K (P (eAxis j))):=
        congrArg (fun m=>tensor m (K (P (eAxis i))) (K (P (eAxis j)))) sameX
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
  exact paint

/-- First fix the true physical marked terminal and its matched stationary
time. One positive range of original radii works for *every* sharp parameter,
including zero, in every original receiving tile of the same marked sphere.
This is a geometric pressure of the genuine base time, independent of any
filling, maximal root, lapse estimator, or choice of a second reference. -/
theorem c30rTod6_the_same_counted_end_uniformly_pays_the_true_affine_time_pressure_on_its_actual_deep_spheres_in_every_receiving_original_chart_for_all_sharp_parameters
    {C:Type*}[TopologicalSpace C](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:ℝ)(T Sclock:M→ℝ)
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (clock:∀t q,T (N.product (t,q)).val=t)(write:ℝ→C→M)
    (event:∀l>a,∀v,(N.product (0,e.symm (l,v))).val=write l v)
    (germ:∀l>a,∀v,T=ᶠ[𝓝 (N.product (0,e.symm (l,v))).val] Sclock)
    (material:OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe Sclock write):
    letI:=H.actualOrbitChartedSpace
    ∃d>0,∃m>0,∀r∈Ioo (0:ℝ) d,∀v:C,let q:=e.symm (-Real.log r,v)
    ∀p:Q,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
    let z:=c30rTod5OriginalLiftAt H p q 0
    m/r^2≤graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) z:=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  obtain ⟨d,m,dp,mp,raw⟩:=material
  refine ⟨min d (Real.exp (-a)),lt_min dp (Real.exp_pos _),m,mp,?_⟩
  intro r hr v q p qp s hs z
  have small:r<Real.exp (-a):=hr.2.trans_le (min_le_right _ _)
  have l:a < -Real.log r:=by
    have less:Real.log r < -a:=(Real.log_lt_log hr.1 small).trans_eq (Real.log_exp _)
    linarith only [less]
  obtain ⟨X,x,re,raws⟩:=raw r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ v
  have seen:X x=(N.product (0,q)).val:=re.trans (event _ l v).symm
  have flow0:H.flow.eval 0∘X=X:=funext (fun w=>H.flow.zero (X w))
  let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) x
  have rs:G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial (Sclock∘X) x)≤ -m/r^2:=by
    simpa only [flow0,G] using (raws 0).2 s hs
  have Tloc:ContMDiffAt STModel RModel ∞ T (X x):=by
    rw [seen]
    exact Ts.contMDiffAt (H.actualOutside_isOpen.mem_nhds (N.product (0,q)).property)
  obtain ⟨diff,price⟩:=c30rTod6_the_actual_sharp_inverse_of_the_original_stationary_clock_at_any_true_event_reads_exactly_its_native_covector_in_every_regular_physical_writer
    N Qe T clock p q 0 s X x seen Tloc (isUnit_iff_ne_zero.mpr rs.1.ne) qp
  have sameTime:T=ᶠ[𝓝 (X x)]Sclock:=seen.symm ▸ germ _ l v
  have pulled:=sameTime.comp_tendsto diff.continuousAt
  have eq:chartPartial (T∘X) x=chartPartial (Sclock∘X) x:=by
    funext k
    change fderiv ℝ (T∘X) x (eAxis k)=fderiv ℝ (Sclock∘X) x (eAxis k)
    rw [pulled.fderiv_eq]
  rw [show graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) z =
       -((c30rGSharpFromOriginal N Qe p s z)⁻¹) 0 0 from
      c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric _ _,
      price,show (fun i=>chartPartial (T∘X) x i)=chartPartial (Sclock∘X) x from eq]
  change m/r^2 ≤ -c30rTod5ActualClockDualSquare G (chartPartial (Sclock∘X) x)
  simpa only [neg_div,neg_neg] using neg_le_neg rs.2
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_sharp_inverse_of_the_original_stationary_clock_at_any_true_event_reads_exactly_its_native_covector_in_every_regular_physical_writer
#print axioms EMClassification.Tod4.c30rTod6_the_same_counted_end_uniformly_pays_the_true_affine_time_pressure_on_its_actual_deep_spheres_in_every_receiving_original_chart_for_all_sharp_parameters
