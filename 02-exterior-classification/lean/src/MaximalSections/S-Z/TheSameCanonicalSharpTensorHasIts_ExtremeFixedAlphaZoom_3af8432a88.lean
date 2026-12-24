import C30RTod5TheActualOriginalPhysicalPullAtEveryNonsingularWrittenPointOwnsItsFullLorentzFrameAndSameSymmetry
import C30RTod5TheSameUnchangedRawMetricProducesItsOpenTrueParameterRoomR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

theorem c30rTod5_the_original_sharp_tensor_has_its_genuine_lorentz_coframe_at_any_actual_physical_event_with_positive_denominators
    (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(x:M)
    (hq:0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x))(hp:0<c30rSharpFactor Q s x):
    ∃F:TVec x≃L[ℝ]E,∀u v,c30rGlobalSharpTensor Q s x u v=graphMinkowskiPair (F u) (F v):=by
  let A:=c30rSharpFactor Q s x
  let r:=Real.sqrt A
  obtain ⟨E',P⟩:=H.lorentz x
  let J:=ContinuousLinearEquiv.equivOfInverse (c30rNativeFiberRank H s x) (c30rNativeRankUndo H s x)
    (fun v=>(c30rTod5_native_rank_has_its_true_inverse_on_the_open_original_denominator_room s x hq v).1)
    (fun v=>(c30rTod5_native_rank_has_its_true_inverse_on_the_open_original_denominator_room s x hq v).2)
  let F:=J.trans (E'.trans (c30rAmbientDilation r (Real.sqrt_pos.mpr hp).ne'))
  refine ⟨F,?_⟩
  intro u v
  have coord (w:TVec x)(i:Ix4):F w i=r*E' (J w) i:=rfl
  rw [c30rTod5_native_rank_is_the_actual_physical_congruence_on_the_open_original_denominator_room Q s x hq,P]
  unfold graphMinkowskiPair
  simp only [coord]
  have sq:r*r=A:=by simpa [r,pow_two] using Real.sq_sqrt hp.le
  change A*(-(E' (J u) 0*E' (J v) 0)+∑ i:Ix3,E' (J u) i.succ*E' (J v) i.succ)=_
  rw [mul_add,Finset.mul_sum]
  have cons(i:Ix4):A*(E' (J u) i*E' (J v) i)=r*E' (J u) i*(r*E' (J v) i):=by rw [←sq];ring
  simp only [mul_neg,cons]

/-- Unlike the special positive-gravity zoom, the genuine writer
here can be the normalized fixed-alpha extreme writer, with no
bifurcation event or normal coordinate specification. -/
theorem c30rTod5_the_true_sharp_pull_of_any_unchanged_spacetime_writer_has_its_own_four_lorentz_legs_at_every_regular_physical_parameter
    (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(X:E→M)(z:E)
    (hq:0<sharpQ (c30rSourceLambda s) (c30rOriginalF H (X z)))
    (hp:0<c30rSharpFactor Q s (X z)):
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)
    IsUnit (G z).det→
    (G z).transpose=G z ∧ ∃L:E≃L[ℝ]E,∀v w,
      chartB G z v w=graphMinkowskiPair (L v) (L w):=by
  intro G det
  let J:=mfderiv NativeSpaceTimeModel STModel X z
  have ji:Function.Injective J:=
    (c30rTod5_the_same_actual_physical_spacetime_writer_has_full_native_rank_from_its_own_nondegenerate_lorentz_pull
      (c30rGlobalSharpTensor Q s) X z det).1
  have js:Function.Surjective J:=(LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp ji
  obtain ⟨A,ar⟩:=c30rTod5_the_original_sharp_tensor_has_its_genuine_lorentz_coframe_at_any_actual_physical_event_with_positive_denominators Q s (X z) hq hp
  let L₀:=LinearEquiv.ofBijective J.toLinearMap ⟨ji,js⟩
  let L:=L₀.toContinuousLinearEquiv.trans A
  refine ⟨?_,L,?_⟩
  · ext i j
    change c30rGlobalSharpTensor Q s (X z) (J (eAxis j)) (J (eAxis i))=
      c30rGlobalSharpTensor Q s (X z) (J (eAxis i)) (J (eAxis j))
    rw [ar,ar]
    unfold graphMinkowskiPair
    rw [mul_comm ((A (J (eAxis j))) 0) ((A (J (eAxis i))) 0)]
    congr 1
    exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
  intro v w
  rw [c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent]
  exact ar (J v) (J w)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_sharp_pull_of_any_unchanged_spacetime_writer_has_its_own_four_lorentz_legs_at_every_regular_physical_parameter
