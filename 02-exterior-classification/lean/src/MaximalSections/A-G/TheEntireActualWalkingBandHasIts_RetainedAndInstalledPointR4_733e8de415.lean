
import C30RTod5TheActualFillingClockIsTemporalOnItsOwnRealEndBufferR2
import C30RTod5EveryPointOfTheTrueLongBandKeepsTheExactOriginalHeadDepthAndTheCorrectUnroundedPhysicalPhaseOnItsRetainedSideR2
import C30RTod5TheTrueOriginalEndClockAutomaticallyMakesItsOwnAnnularSharpTensorTemporalR4
import C30RTod5TheActualSameCofinalRimAtlasPaysPhysicalScalarsAndSignedDoubleDomainsForItsWholePositiveBandR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {M S I T E:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Finite I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
variable {K:Set (C30RBase H)}{d:K→ℝ}
variable [NormedAddCommGroup E][NormedSpace ℝ E]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L:(ℝ×E)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L (Option I)}
local notation "X" => ActualFillingDouble d
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local instance : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace

set_option maxHeartbeats 0 in
/-- The original global clock is temporal at every real point of the
retained tails, not just on the annular interpolation supports. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualTemporalOnItsOwnDeepRetainedPoint
    {δ:ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
    (old:Bool×C30RBase H)(terminal:T)
    (B:C30RTod5ActualSharpFillingRimAtlas (Q:=C30RBase H) Y)(m:Option I→ℝ)
    (price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ)
    (s:ℝ)(hs:s∈Icc δ (1:ℝ))(j:C30RTod5SignedFillIndex H T)(x:X)
    (Xj:x∈((A.closedWrittenDoubleCover.repackNative L).chart j).source)
    (gap:c30rOriginalF H (N.product (0,x.val.2.val)).val<1)
    (i:Option I)(xs:x.val.2.val∈(B.log i).source)(deep:m i≤(B.log i x.val.2.val).1) :
    (((W.actualWholePhysicalFill old terminal).actualTensor s j
      ((A.closedWrittenDoubleCover.repackNative L).chart j x))⁻¹) 0 0<0 := by
  classical
  by_cases Z:x∈R.actualTemporalEndZone
  · exact W.actualClockInTheWholeRealTemporalBuffer old terminal s hs j x Xj Z
  have U:x.val.2∉R.baseClosed:=by
    intro u
    obtain ⟨l,Lx,h⟩:=mem_iUnion.mp u
    exact Z (mem_iUnion.mpr ⟨l,Lx,h.trans_lt (R.hiLtOpen l)⟩)
  let C:=A.closedWrittenDoubleCover.repackNative L
  let F:=W.actualWholePhysicalFill old terminal
  have dp := C30RTod5PhysicalEndModelsForTheSameRadialRoster.genuineOldDistancePositive R x.val.2 U
  obtain ⟨p,P⟩:=A.cover_pos x.val.2 dp
  have absRead:=actualFillingDouble_abs_coordinate d A.dnonneg x
  have nz:x.val.1≠0:=by
    intro h
    rw [h,abs_zero] at absRead
    exact dp.ne' absRead.symm
  have reg:∃b:Bool,x∈(C.chart (.inl (b,p))).source:=by
    by_cases V:0<x.val.1
    · refine ⟨true,?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,p))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,p))]
      exact ⟨P,V⟩
    · refine ⟨false,?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,p))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,p))]
      exact ⟨P,lt_of_le_of_ne (le_of_not_gt V) nz⟩
  obtain ⟨b,xb⟩:=reg
  let k:C30RTod5SignedFillIndex H T:=.inl (b,p)
  let y:=C.chart k x
  let z:=actualAxisRepack.symm (0,y)
  let B₀:=(W.physicalRoomBook old terminal).physicalFilling
  let orb:C30RTod5ActualFillRoomIndex (C30RBase H) T:=.original (b,p)
  have xr:x∈B₀.room orb:=⟨xb,U⟩
  have zi:c30rInsideSource H p z:=((W.physicalRoomBook old terminal).oldPrice orb (by trivial) s hs x xr).1
  have v:=W.oldChartReads (b,p) x xb
  have v₁:c30rSourceRoom N p z=(N.product (0,x.val.2.val)).val:=v.1
  have v₂:((c30rSourceMetric N p z)⁻¹) 0 0=c30rTod5OriginalTrueOrbitInverseClock N x.val.2.val:=v.2
  have vf:=congrArg (c30rOriginalF H) v₁
  have f:c30rOriginalF H (c30rSourceRoom N p z)<1:=vf.trans_lt gap
  have raw:((c30rGSharpFromOriginal N Qe p s z)⁻¹) 0 0<0:=
    (c30rTod5_the_real_AF_and_inner_annuli_pay_the_sharp_clock_sign_from_their_own_original_scalar_prices
      N Qe p z zi s (W.band hs) f (by
        rcases price i x.val.2.val xs deep s hs with ⟨lam₀,l₀,l₁,ff,bb⟩|⟨A₀,A₁,ff,bb⟩
        · exact Or.inl ⟨lam₀,l₀,l₁,ff.trans_eq vf.symm,v₂.trans_le bb⟩
        · exact Or.inr ⟨A₀,A₁,ff.trans_eq vf.symm,v₂.trans_le bb⟩)).2
  have read:F.actualTensor s k y=c30rGSharpFromOriginal N Qe p s z:=by
    have t:=B₀.actual_physical_filling_reads_its_written_home s hs orb x xr
    have o:=(C.true_transition_reads_the_same_point k k x xb xb).2
    let J:=actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition k k) y)
    have q:=C.true_stationary_overlap_blocks k k k x xb xb xb
    have J1:J=1:=q.1.trans q.2.1
    change F.actualTensor s k y=J.transpose*c30rGSharpFromOriginal N Qe p s
      (actualAxisRepack.symm (0,C.trueTransition k k y))*J at t
    rwa [J1,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,o] at t
  have det (j₀:C30RTod5SignedFillIndex H T) (X₀:x∈(C.chart j₀).source):
      (F.actualTensor s j₀ (C.chart j₀ x)).det≠0:=
    (F.physical_sign_and_frame hs (i:=j₀) ((C.chart j₀).map_source X₀)).1.ne
  have eq:=F.glued_covariance hs j k x ⟨Xj,xb⟩
  exact ((actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    (actualSpatialJacobian (C.trueTransition j k) (C.chart j x)) _ _ (det j Xj) (det k xb) eq).1).trans_lt (read.symm ▸ raw)

set_option maxHeartbeats 0 in
/-- Covers the entire genuine long signed band, including the two
unchanged end pages, both physical shoulders, and the joined model. -/
theorem c30rTod5_the_whole_real_walking_band_has_the_actual_sharp_time_covector_from_its_original_early_log_head_on_both_retained_and_installed_pages
    {δ:ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
    (old:Bool×C30RBase H)(terminal:T)
    (B:C30RTod5ActualSharpFillingRimAtlas (Q:=C30RBase H) Y)(m:Option I→ℝ)
    (price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ)
    (i:Option I)(φ:ℝ→ℝ)(p:OpenPartialHomeomorph ℝ ℝ)(a b c h:ℝ)
    (E₀:C30RTod5PhysicalLongRadialBand φ p a b c)
    (bh:B.base i<h)(early:a<h)(late:h<c)(deep:m i≤h)
    (t:ℝ)(tt:t∈Icc (0:ℝ) 1)(θ:Ang i)(x:X)
    (write:x.val.2.val=(B.log i).symm (E₀.extended.symm |E₀.ψ h*(1-2*t)|,θ))
    (gap:c30rOriginalF H (N.product (0,x.val.2.val)).val<1)
    (s:ℝ)(hs:s∈Icc δ (1:ℝ))(j:C30RTod5SignedFillIndex H T)
    (Xj:x∈((A.closedWrittenDoubleCover.repackNative L).chart j).source) :
    (((W.actualWholePhysicalFill old terminal).actualTensor s j
      ((A.closedWrittenDoubleCover.repackNative L).chart j x))⁻¹) 0 0<0 := by
  let l:=E₀.extended.symm |E₀.ψ h*(1-2*t)|
  have d₁:h≤l:=(c30rTod5_the_literal_original_depth_of_each_walking_band_stays_past_its_one_fixed_head_and_retains_its_native_physical_phase
    E₀ h early late t tt).2.2.2.2.1
  have T₀:(l,θ)∈(B.log i).target:=by
    rw [B.target]
    exact ⟨bh.trans_le d₁,mem_univ _⟩
  have xS:x.val.2.val∈(B.log i).source:=write ▸ (B.log i).map_target T₀
  have xD:(B.log i x.val.2.val).1=l:=congrArg Prod.fst (write ▸ (B.log i).right_inv T₀)
  exact W.actualTemporalOnItsOwnDeepRetainedPoint old terminal B m price s hs j x Xj gap i xS
    (xD.symm ▸ deep.trans d₁)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualTemporalOnItsOwnDeepRetainedPoint
#print axioms EMClassification.Tod4.c30rTod5_the_whole_real_walking_band_has_the_actual_sharp_time_covector_from_its_original_early_log_head_on_both_retained_and_installed_pages
