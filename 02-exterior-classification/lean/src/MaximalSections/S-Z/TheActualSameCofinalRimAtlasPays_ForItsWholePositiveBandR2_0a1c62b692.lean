import C30RTod5TheActualOuterAndInnerTailLimitsSupplyTheWholeAnnularClockPricesR4
import C30RTod5TheSameTrueHarmonicRindlerAndExtremeEndModelsInstallOneActualCofinalDoubleForTheEntirePositiveDeformationBandR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type*}[Finite I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Ω" => (ℝ×ℝ)
local notation "Idx" => (Option I)
local notation "Ang" => C30RTod5SharpRimAngle Y
local instance : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace

def C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Idx→ℝ)(δ:ℝ):Prop:=
    letI:=H.actualOrbitChartedSpace
    ∀i (q:Q),q∈(B.log i).source→m i≤(B.log i q).1→∀s∈Icc δ 1,
    let f:=c30rOriginalF H (N.product (0,q)).val
    let b:=c30rTod5OriginalTrueOrbitInverseClock N q
    (∃lam:ℝ,c30rSourceLambda s≤lam ∧ lam<1 ∧ 1-(1-lam)^2/4≤f ∧ b≤ -1+(1-lam)^2/4) ∨
    (∃C:ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C))

set_option maxHeartbeats 0 in
/-- Select later cuts of the same actual charted and counted orbit
book. The new cutoff is only a numerical deep threshold; the original
collars, angular labels and harmonic chart remain literally those of B. -/
theorem c30rTod5_the_actual_outer_and_inner_scalar_prices_choose_one_late_physical_filling_roster_for_the_whole_positive_band
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(z:Ang none)
    (rooms:∀i,(C.room i:Set Q)=(B.log i).source)
    (depth:∀i,C.depth i=fun q=>(B.log i q).1)
    (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(h₀:ℝ)
    (target:eAF.target=Ioi h₀×ˢ(univ:Set ActualEndUnitSphere))
    (src:(B.log none).source=eAF.source)
    (written:∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2))
    (inner:∀i:I,∃D≥0,∀u:ℝ,∃l:ℝ,∀x≥l,∀y:Y i,
      let q:=(B.log (some i)).symm (x,y);
      -D≤c30rOriginalF H (N.product (0,q)).val ∧ c30rTod5OriginalTrueOrbitInverseClock N q≤ -u)
    (outer:∀η>0,∃l:ℝ,∀x≥l,∀y:ActualEndUnitSphere,
      let q:=eAF.symm (x,y);
      1-η≤c30rOriginalF H (N.product (0,q)).val ∧ c30rTod5OriginalTrueOrbitInverseClock N q≤ -1+η)
    (δ:ℝ)(dp:0<δ):
    ∃m:Idx→ℝ,(∀i,a i≤m i) ∧ C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L ∧
      C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:SimplyConnectedSpace H.actualOutsideOpen:=H.actualOutside_simplyConnected
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:=B.ch
  letI (i:Idx) : CompactSpace (Ang i) := by cases i <;> infer_instance
  let e:=B.log
  let mode:=c30rTod5IsOriginalAFLabel (I:=I)
  have readAF(x:ℝ)(y:Ang none)(hx:h₀<x):(e none).symm (x,y)=eAF.symm (x,y.down):=by
    let q:=eAF.symm (x,y.down)
    have xt:(x,y.down)∈eAF.target:=by rw [target];exact ⟨hx,mem_univ _⟩
    have qs:q∈(e none).source:=src.symm ▸ eAF.map_target xt
    have qv:(e none) q=(x,y):=by
      change (B.log none) q=_
      rw [written q,show eAF q=(x,y.down) from eAF.right_inv xt]
      rfl
    exact qv ▸ (e none).left_inv qs
  have far:∀i,mode i=true→∀η>0,∃ l:ℝ,∀x≥l,∀y:Ang i,
      let q:=(e i).symm (x,y);
      1-η≤c30rOriginalF H (N.product (0,q)).val ∧ c30rTod5OriginalTrueOrbitInverseClock N q≤ -1+η:=by
    intro i out η ep
    cases i with
    | none=>
      obtain ⟨l,p⟩:=outer η ep
      refine ⟨max (h₀+1) l,?_⟩
      intro x hx y q
      have x₀:h₀<x:=(lt_add_one _).trans_le ((le_max_left _ _).trans hx)
      change 1-η≤c30rOriginalF H (N.product (0,(e none).symm (x,y))).val ∧
        c30rTod5OriginalTrueOrbitInverseClock N ((e none).symm (x,y))≤ -1+η
      rw [readAF x y x₀]
      exact p x ((le_max_right _ _).trans hx) y.down
    | some i=>simp [mode,c30rTod5IsOriginalAFLabel] at out
  have near:∀i,mode i=false→∃D≥0,∀u:ℝ,∃l:ℝ,∀x≥l,∀y:Ang i,
      let q:=(e i).symm (x,y);
      -D≤c30rOriginalF H (N.product (0,q)).val ∧ c30rTod5OriginalTrueOrbitInverseClock N q≤ -u:=by
    intro i inr
    cases i with
    | none=>simp [mode,c30rTod5IsOriginalAFLabel] at inr
    | some i=>exact inner i
  obtain ⟨h,hb⟩:=c30rTod5_one_cofinal_selection_of_all_real_depths_pays_the_end_clock_price_on_every_later_actual_shell N e mode δ dp far near
  let m(i:Idx):ℝ:=max (a i) (h i)
  have surj:Surjective (fun p:H.actualOutsideOpen=>(N.product.symm p).2):=by
    intro q
    exact ⟨N.product (0,q),congrArg Prod.snd (N.product.symm_apply_apply (0,q))⟩
  have qc:IsPreconnected (univ:Set Q):=by
    have ss:=isPreconnected_univ.image (fun p:H.actualOutsideOpen=>(N.product.symm p).2)
      (continuous_snd.comp N.productInverseSmooth.continuous).continuousOn
    rwa [image_univ,surj.range_eq] at ss
  letI:PreconnectedSpace Q:=⟨qc⟩
  refine ⟨m,fun _=>le_max_left _ _,?_,?_⟩
  · exact c30rTod5_one_genuine_cofinal_sequence_has_its_actual_full_signed_gap_and_exact_prescribed_physical_ratios
      C e B.base m B.target rooms depth mode B.angle (fun i y=>⟨y,B.angleCover i y⟩)
      B.logSmooth B.invSmooth B.angleSmooth B.angleInvSmooth L none z
  · intro i q hq d s sp
    exact hb i q hq ((le_max_right _ _).trans d) s sp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_outer_and_inner_scalar_prices_choose_one_late_physical_filling_roster_for_the_whole_positive_band
