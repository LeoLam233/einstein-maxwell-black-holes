import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

variable {M S E T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
 {L:(ℝ×E)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}

private def c30rTod5CurrentPureCapRadialLeg (l:ℝ)(z:ℝ×ℝ×E):ℝ×ℝ×E := (z.1,z.2.1/l,z.2.2)

private theorem c30rTod5_the_normalized_current_cap_radial_leg_exactly_reads_the_true_unrounded_physical_column
    (q r l:ℝ)(l₀:l≠0)(g:E→L[ℝ]E→L[ℝ]ℝ)(Y:E)(u v:ℝ×ℝ×E):
    c30rTod5StationaryPhysicalCappedTube q (r/l^2) g Y u v=
      c30rTod5StationaryPhysicalCappedTube q r g Y
        (c30rTod5CurrentPureCapRadialLeg l u) (c30rTod5CurrentPureCapRadialLeg l v):=by
  have h:(r/l^2)*u.2.1*v.2.1=r*(u.2.1/l)*(v.2.1/l):=by field_simp [l₀] <;> ring
  simp only [c30rTod5StationaryPhysicalCappedTube,c30rTod5CurrentPureCapRadialLeg,h]

set_option maxHeartbeats 0 in
/-- This is the actual installed pure cap of either original inner
type, not a model elsewhere on the end. Its signed radial tangent
is divided by the original gap, while its rounded radius appears
only as a coefficient. The time and two screen columns are
unchanged, including the true original angular drift. -/
theorem c30rTod5_the_same_installed_pure_inner_cap_reads_its_current_stationary_four_pair_at_each_actual_parameter_with_exactly_one_signed_radial_unit
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {band:Set ℝ}
    (P:C30RTod5OriginalAngularCapSeed R band)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
    (s:ℝ)(hs:s∈band)
    (old:Bool×C30RBase H)(terminal:T)(j:T)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (inner:P.kind (R.label j)≠.asymptoticallyFlat)(clock:P.timeUnits (R.label j)=1)
    (x:ActualFillingDouble d)(inCap:x∈R.physicalRoom (.cap j))
    (src:x∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).source):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let y:=C.chart (.inr j) x
    let F:=W.actualWholePhysicalFill old terminal
    let l:=P.gapUnits (R.label j)
    let z:ℝ×E:=(s,(L.symm y).2)
    let r:=c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm y).1/l)
    let Γ:=P.Γ j z
    let g:=P.γ j z
    let Y:=P.Y j z
    let V:=P.W j z
    let f(v:SpaceTimeModel):ℝ×ℝ×E:=
      c30rTod5CurrentPureCapRadialLeg l (c30rTod5TrueSignedTubeColumns L v)
    C30RTod5WrittenTemporalTensor (F.actualTensor s (.inr j) y) ∧
    (if P.kind (R.label j)=.nondegenerate then
      ∀u v,actualFillingPair4 (F.actualTensor s (.inr j) y) u v=
        c30rTod5StationaryPhysicalCappedTube (Γ*(P.κ (R.label j)*r)^2) Γ g Y (f u) (f v)
    else
      ∀u v,actualFillingPair4 (F.actualTensor s (.inr j) y) u v=
        c30rTod5StationaryPhysicalCappedTube (Γ*r^2) (Γ/r^2) g (Y+r • V) (f u) (f v)):=by
  intro C y F l z r Γ g Y V f
  let X:=P.producesIntrinsicCaps
  have eq:F.actualTensor s (.inr j) y=X.writtenModel j s y:=by
    have a: F.actualTensor s (.inr j) y=W.model j s y:=
      (W.physicalRoomBook old terminal).physicalFilling.actual_physical_filling_reads_its_written_home
        s hs (.cap j) x inCap
    rw [a,same]
  obtain ⟨temp,read⟩:=X.actualModelRead j s y hs ((C.chart (.inr j)).map_source src)
  refine ⟨eq.symm ▸ temp,?_⟩
  have lp:l≠0:=(P.gapUnitsPos (R.label j)).ne'
  have rad t q (u v:SpaceTimeModel):
      c30rTod5StationaryPhysicalCappedTube t (q/l^2) g
        (if P.kind (R.label j)=.nondegenerate then Y else Y+r • V)
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v)=
      c30rTod5StationaryPhysicalCappedTube t q g
        (if P.kind (R.label j)=.nondegenerate then Y else Y+r • V) (f u) (f v):=
    c30rTod5_the_normalized_current_cap_radial_leg_exactly_reads_the_true_unrounded_physical_column
      t q l lp g _ _ _
  let rb:ℝ:=match P.kind (R.label j) with
    | .asymptoticallyFlat=>c30rTod5TrueOuterRadius (P.scale (R.label j)) (3*P.scale (R.label j)-|(L.symm y).1/l|)
    | _=>r
  cases k:P.kind (R.label j) with
  | asymptoticallyFlat=>exact (inner k).elim
  | nondegenerate=>
    rw [if_pos rfl]
    intro u v
    rw [eq,read]
    have time:X.timeWeight j (s,y)=(P.timeUnits (R.label j))^2 * (Γ*(P.κ (R.label j)*r)^2):=by
      change (P.timeUnits (R.label j))^2 * (match P.kind (R.label j) with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
        | .nondegenerate=>Γ*(P.κ (R.label j)*rb)^2
        | .degenerate=>Γ*rb^2)=_
      simp only [rb,k]
    have radial:X.radialWeight j (s,y)=Γ/l^2:=by
      change (match P.kind (R.label j) with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s
        | .nondegenerate=>Γ
        | .degenerate=>Γ/rb^2)/l^2=_
      simp only [rb,k]
    have screen:X.screen j (s,y)=g:=by
      change (match P.kind (R.label j) with
        | .asymptoticallyFlat=>_ | _=>(1:ℝ)) • g=g
      rw [k,one_smul]
    have drift:X.drift j (s,y)=Y:=by
      change P.timeUnits (R.label j) • (match P.kind (R.label j) with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>Y
        | .degenerate=>Y+rb • V)=_
      simp only [rb,k,clock,one_smul]
    rw [time,clock,one_pow,one_mul,radial,screen,drift]
    simpa only [k,if_pos rfl,if_true] using rad (Γ*(P.κ (R.label j)*r)^2) Γ u v
  | degenerate=>
    have nd:C30RTod5OriginalCapType.degenerate≠.nondegenerate:=fun h=>nomatch h
    rw [if_neg nd]
    intro u v
    rw [eq,read]
    have time:X.timeWeight j (s,y)=(P.timeUnits (R.label j))^2 * (Γ*r^2):=by
      change (P.timeUnits (R.label j))^2 * (match P.kind (R.label j) with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
        | .nondegenerate=>Γ*(P.κ (R.label j)*rb)^2
        | .degenerate=>Γ*rb^2)=_
      simp only [rb,k]
    have radial:X.radialWeight j (s,y)=(Γ/r^2)/l^2:=by
      change (match P.kind (R.label j) with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s
        | .nondegenerate=>Γ
        | .degenerate=>Γ/rb^2)/l^2=_
      simp only [rb,k]
    have screen:X.screen j (s,y)=g:=by
      change (match P.kind (R.label j) with
        | .asymptoticallyFlat=>_ | _=>(1:ℝ)) • g=g
      rw [k,one_smul]
    have drift:X.drift j (s,y)=Y+r • V:=by
      change P.timeUnits (R.label j) • (match P.kind (R.label j) with
        | .asymptoticallyFlat=>0
        | .nondegenerate=>Y
        | .degenerate=>Y+rb • V)=_
      simp only [rb,k,clock,one_smul]
    rw [time,clock,one_pow,one_mul,radial,screen,drift]
    simpa only [k,if_neg nd] using
      rad (Γ*r^2) (Γ/r^2) u v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_installed_pure_inner_cap_reads_its_current_stationary_four_pair_at_each_actual_parameter_with_exactly_one_signed_radial_unit
