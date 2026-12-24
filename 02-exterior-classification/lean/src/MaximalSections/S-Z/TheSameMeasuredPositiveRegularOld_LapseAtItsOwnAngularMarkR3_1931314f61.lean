import C30RTod5TheSameActualOddFiniteOldGraphIsSmoothAndMaximalInItsOwnSignedLorentzRoomFromItsTruePositiveHalfAndOriginalJetReserve
import C30RTod5TheSameTrueFiniteOldNormalAndItsSignedWholeLocalRoofDirectlyPayTheNativeJacobiTraceInEveryOriginalAngularOpening
import C30RTod5TheSameActualOldFiniteGraphEventAutomaticallyMakesItsOwnPositiveOrbitReaderSmoothBeforeTransferringTheJacobiTrace
import C30RTod5TheActualOldExtremeKillingLapseDecaysWithItsOwnSmallTimeLegAndTheThreeMeasuredFirstHeightColumnsR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The same physical old positive half in a genuine regular finite
receiver generates its odd smooth signed graph locally. Its old
unit Killing lapse is the one of the original chosen Jacobi book
and is zero along that genuine regular face in the limit. This
uses only the actual old graph on the positive half; no artificial
normal or spacetime event is introduced on the reflected side. -/
theorem c30rTod5_the_same_actual_regular_finite_old_half_uses_its_own_signed_maximal_extension_to_pay_the_native_old_lapse_near_each_original_corotating_foot
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C A)
    (ζ:ℝ×C→C)(t:ℝ×C→ℝ)(κ B:ℝ)(y:C)(ya:y∈a.source)
    (X:E→M)(q:V→Q)(G:Cov2)(T:E→E)(W:Set E)(Wo:IsOpen W)
    (gC:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
    (det:∀z∈W,(G z).det<0)(sym:∀z∈W,(G z).transpose=G z)
    (lor:∀z∈W,∃L:E≃L[ℝ]E,∀a b,actualFillingPair4 (G z) a b=graphMinkowskiPair (L a) (L b))
    (refl:actualGraphFaceMetricPull G=G)(ts:ContDiffOn ℝ ∞ T W)
    (vf:∀z∈W,T z 0=κ*z 1 ∧ T z 1=κ*z 0)
    (b:V→ℝ)(bz:∀x,x 0=0→b x=0)
    (d m A₀:ℝ)(dp:0<d)(mp:0<m)(L:NNReal):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N u
    let z:=c30rTod5ActualFiniteAngularFoot (a y)
    let w:=actualGraphOddExtension b
    let j:=actualGraphTiltedRepackImmersion w
    let jb:=actualGraphTiltedRepackImmersion b
    let F:=fun p:ℝ×C=>(Real.exp (-p.1)*Real.cosh (t p))•endUnitAxis 0+c30rTod5ActualFiniteAngularFoot (a (ζ p))
    actualAxisRepack.symm (0,z)∈W→G (actualAxisRepack.symm (0,z)) 0 0<0→
    ContDiffOn ℝ ∞ b (ball z d∩actualGraphFaceHalf)→
    LipschitzOnWith L w (closedBall z d)→
    (∀x∈ball z d,actualGraphFaceJetSpacetime (actualGraphOddJet b x)∈W)→
    (∀x∈closedBall z (d/2),‖(actualGraphFullJetDisplay w x).2.2‖≤A₀ ∧
      m≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w x))→
    (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball z d∩actualGraphFaceHalf→
      (∫x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=0)→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ S→
    (∀x∈ball z d,0<x 0→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X (jb x)∧
      X (jb x)=S (q x)∧G (jb x)=restMassActualNativeSpacetimeTensorPull X H.g (jb x)∧
      mfderiv NativeSpaceTimeModel STModel X (jb x) (T (jb x))=H.T (X (jb x)))→
    (∀p∈e.target,ζ p∈a.source→|t p|≤B)→
    (∀p∈e.target,ζ p∈a.source→F p∈ball z d→q (F p)=e.symm p)→
    ∀ε>0,∃O:Set C,IsOpen O ∧ y∈O ∧ ∃ρ>0,∀p∈e.target,
      ζ p∈O→Real.exp (-p.1)<ρ→|K.N (e.symm p)|<ε:=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro S z w j jb F zW zt bs lip img price eq us ss written tilt atRead
  have z0:z 0=0:=by simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  obtain ⟨r,rp,wS,_,pos⟩:=
    c30rTod5_the_same_positive_physical_old_graph_extends_smoothly_and_satisfies_its_true_nonstationary_maximal_equation_in_the_actual_signed_room
      G W Wo gC det sym lor refl b z z0 bz zW zt d m A₀ dp mp L bs lip img price eq
  let r₁:=min r (d/2)
  have r₁p:0<r₁:=lt_min rp (half_pos dp)
  let U:=ball z r₁
  have Uo:IsOpen U:=isOpen_ball
  have Ur:U⊆ball z r:=ball_subset_ball (min_le_left _ _)
  have Ud:U⊆ball z d:=ball_subset_ball ((min_le_right _ _).trans (half_lt_self dp).le)
  have Uc:U⊆closedBall z (d/2):=ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))
  have wS₁:ContDiffOn ℝ ∞ w U:=wS.mono Ur
  have same(x:V)(hx:x∈U)(xp:0<x 0):j x=jb x:=by
    change actualAxisRepack.symm (actualGraphOddExtension b x,x)=actualAxisRepack.symm (b x,x)
    rw [pos x (Ur hx) xp.le]
  have Wj:MapsTo j U W:=by
    intro x hx
    have h:=img x (Ud hx)
    rw [c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height b x] at h
    exact h
  have ps(x:V)(hx:x∈U):0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j x):=
    mp.trans_le ((c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure G w x) ▸ (price x (Uc hx)).2)
  have qg(x:V)(hx:x∈U)(xp:0<x 0):
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X (j x) ∧
      X (j x)=S (q x) ∧ G (j x)=restMassActualNativeSpacetimeTensorPull X H.g (j x) ∧
      mfderiv NativeSpaceTimeModel STModel X (j x) (T (j x))=H.T (X (j x)):=by
    rw [same x hx xp]
    exact written x (Ud hx) xp
  have full(x:V)(hx:x∈U)(xp:0<x 0):
      MDifferentiableAt CutModel CutModel q x∧MDifferentiableAt NativeSpaceTimeModel STModel X (j x)∧
      X (j x)=S (q x)∧G (j x)=restMassActualNativeSpacetimeTensorPull X H.g (j x)∧
      mfderiv NativeSpaceTimeModel STModel X (j x) (T (j x))=H.T (X (j x)):=by
    have ho:IsOpen (U∩{y:V|0<y 0}):=Uo.inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0))
    have h:=qg x hx xp
    have sm:=c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
      N u X w q (U∩{y:V|0<y 0}) ho x ⟨hx,xp⟩
      (wS₁.mono inter_subset_left) h.1 (fun z hz=>(qg z hz.1 hz.2).2.1)
    exact ⟨sm.mdifferentiableAt (by simp),h.1.mdifferentiableAt (by simp),h.2⟩
  exact c30rTod5_the_original_old_finite_graph_and_its_same_true_positive_meridian_writer_pay_the_native_jacobi_lapse_at_every_small_angular_opening
    N one K tag e a ζ t κ B y ya X q G w T U W Uo wS₁ ts gC
    (fun z hz=>isUnit_iff_ne_zero.mpr (det z hz).ne) sym us ss (mem_ball_self r₁p) Wj ps
    (fun x hx hx0=>by
      have h:=pos x (Ur hx) (show 0≤x 0 from hx0 ▸ le_rfl)
      exact h.trans (bz x hx0))
    (fun x hx=>by
      have b:=vf (j x) (Wj hx)
      exact b) tilt full (fun p pp py pu=>atRead p pp py (Ud pu))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_regular_finite_old_half_uses_its_own_signed_maximal_extension_to_pay_the_native_old_lapse_near_each_original_corotating_foot
