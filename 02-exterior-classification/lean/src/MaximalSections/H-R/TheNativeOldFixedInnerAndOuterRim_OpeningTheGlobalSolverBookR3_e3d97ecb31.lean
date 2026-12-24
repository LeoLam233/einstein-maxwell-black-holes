import C30RTod5TheSameActualOldSequenceReceivesItsPhysicalFixedOuterOrdinaryAndExtremeRimsFromTheRegisteredWallAndTheRealHarmonicEndR4
import C30RTod5TheActualFixedComparisonRimsOfTheSameOldSequenceCombineItsTruePhysicalWallAndNativeTimeIntoOneOriginalCoreR4
import C30RTod5TheSameFixedHarmonicOuterChartPaysTheActualRetainedOldGraphItsMatchingDeepLogarithmicClockWithoutAnotherFarMarkR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
universe uM uS uY
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- All points on one sufficiently late fixed genuine rim of
the same old sequence, measured by its same native time. -/
def C30RTod5FixedMeasuredRimAnglesOfOneNativeOldSolvedSequence
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (q₀:Q)(f:ℕ→Q→ℝ)(O:ℕ→Set Q)
    {Y:Type uY}[TopologicalSpace Y](e:OpenPartialHomeomorph Q (ℝ×Y)):Prop :=
  ∀d:ℝ,∃s J:ℝ,d<s ∧ 1≤J ∧
    ∀ᶠ n in atTop,∀V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
      ∀y:Y,C30RTod5TheActualRetainedOldPageNativeTimeAngle V (e.symm (s,y))≤J

set_option maxHeartbeats 0 in
/-- The true outer comparison source interfaces with the already
selected sequence by its actual harmonic cutoff radius and its
actual moving heights. The clock is that of this same N, not a
clock from an independent realization. -/
theorem c30rTod5_the_fixed_true_harmonic_outer_rims_of_this_exact_old_sequence_are_paid_by_its_own_harmonic_height_and_original_time
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(readT:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    {Y:Type uY}[TopologicalSpace Y][CompactSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(b:ℝ)(source:e.source=eAF.source)
    (read:∀q∈e.source,(e q).1=Real.log ‖k q‖)
    (et:e.target=Ioi b×ˢ(univ:Set Y))
    (depth:letI:=H.actualOrbitChartedSpace;ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source)
    (q₀:Q)(f:ℕ→Q→ℝ)(O K:ℕ→Set Q)
    (ret:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆O n)
    (inK:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆K n)
    (ε:ℕ→ℝ)(large:Tendsto ε atTop atTop)
    (height:∃r₀ H₀:ℝ,1<r₀ ∧ 0≤H₀ ∧
      ∀ᶠ n in atTop,∀q∈K n,q∈e.source→‖k q‖∈Ioo r₀ (2*ε n)→|f n q|≤H₀):
    C30RTod5FixedMeasuredRimAnglesOfOneNativeOldSolvedSequence N Qe q₀ f O e:=by
  classical
  obtain ⟨r₀,H₀,rr,HH,paid⟩:=height
  obtain ⟨l,clk⟩:=c30rTod5_the_same_old_ADM_harmonic_chart_pays_every_later_true_logarithmic_comparison_clock_on_its_own_matched_time
    N T readT k eAF r rp AF e source read
  let l₀:=max l (Real.log r₀)
  have chart(q:Q)(h:q∈e.source):q∈k.source ∧ r<‖k q‖:=by
    obtain ⟨_,_,_,_,_,p,_,_,_⟩:=AF
    have j:q∈eAF.source:=source ▸ h
    rw [p] at j
    exact j
  refine c30rTod5_a_physically_bounded_original_terminal_pays_one_whole_native_time_rim_for_the_same_old_sequence_beyond_every_given_depth
    N N Qe T readT Ts Tf e b l₀ H₀ HH et depth ?_ q₀ f O ret ?_
  · intro m hm
    obtain ⟨E,_,TM⟩:=clk m ((le_max_left _ _).trans hm)
    exact ⟨E,TM⟩
  · intro L LC Lr
    have KS:L⊆k.source:=fun q hq=>(chart q (Lr hq).1).1
    obtain ⟨b,hb⟩:=(LC.image_of_continuousOn (k.continuousOn.norm.mono KS)).bddAbove
    have eventuallyLarge:∀ᶠ n in atTop,b<ε n:=large.eventually (eventually_gt_atTop b)
    have eventuallyPositive:∀ᶠ n in atTop,0<ε n:=large.eventually (eventually_gt_atTop 0)
    filter_upwards [paid,inK L LC,eventuallyLarge,eventuallyPositive] with n ph pin phigh ppos
    intro q hq
    have qr:0<‖k q‖:=rp.trans (chart q (Lr hq).1).2
    have lt:Real.log r₀<Real.log ‖k q‖:=by
      rw [←read q (Lr hq).1]
      exact (le_max_right _ _).trans_lt (Lr hq).2
    exact ph q (pin hq) (Lr hq).1
      ⟨(Real.log_lt_log_iff (zero_lt_one.trans rr) qr).mp lt,
        (hb ⟨q,hq,rfl⟩).trans_lt (phigh.trans (by linarith only [ppos]))⟩

set_option maxHeartbeats 0 in
/-- The fixed inner comparison source sees the registered
atlas log depths and their exact original angle. Its old
matched cap evidence is used once, without reopening the
classification into four physical kinds. -/
theorem c30rTod5_the_fixed_inner_rim_angles_of_this_exact_old_sequence_are_paid_from_its_same_already_chosen_physical_reader_and_true_height
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<
      actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][Finite (edgeComponents R.sectionSet)]
    (D:PhysicalReferenceForOneOriginalMark R i)(e₀:OpenPartialHomeomorph Q (ℝ×↥i.val))
    (old:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (ch:ChartedSpace Ω ↥i.val)(chEq:ch=U.charted)
    (a κ:ℝ)(ac:U.cut≤a)(J₀:ℝ→↥i.val→M)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(same:e=U.chart)
    (zero:∀s>a,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y)
    (germ:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
      a<(e (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val]U.time.t)
    (q₀:Q)(f:ℕ→Q→ℝ)(O K:ℕ→Set Q)
    (ret:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆O n)
    (inK:∀L:Set Q,IsCompact L→∀ᶠ n in atTop,L⊆K n)
    (height:∃s₀ B₀:ℝ,∀ᶠ n in atTop,∀q∈K n,q∈e.source→s₀≤(e q).1→
      |f n q|≤(if κ=0 then B₀+17*(Real.exp (-(e q).1))^(-(1/2:ℝ))
          else B₀+5*(Real.exp (-s₀))^(1/2:ℝ))):
    letI:=ch
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X)
      (θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
      adm N Qe R F i D e₀ U.chart J₀ U.time.t a ch κ X phase θ →
    C30RTod5FixedMeasuredRimAnglesOfOneNativeOldSolvedSequence N Qe q₀ f O e:=by
  subst e
  intro X phase θ own
  obtain ⟨s₀,B₀,paid⟩:=height
  exact c30rTod5_every_actual_chosen_inner_cap_pays_one_whole_original_native_old_time_rim_beyond_each_depth_on_its_same_sequence
    adm N Qe T Tread Ts Tf R F i D e₀ old U ch chEq a s₀ B₀ κ ac J₀ zero germ
    q₀ f O K ret inK paid X phase θ own

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_true_harmonic_outer_rims_of_this_exact_old_sequence_are_paid_by_its_own_harmonic_height_and_original_time
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_inner_rim_angles_of_this_exact_old_sequence_are_paid_from_its_same_already_chosen_physical_reader_and_true_height
