import _native_ldh_flux_15.C30RSeatFluxTrueInward
import _native_ldh_flux_15.C30RSeatFluxInwardArrays
import C30RSeatEndsCornerTrace
import integration_tod3.RestActualOriginalPhysicalEndReceipt

/-! R20 and the physical M111 room use one and the same end label and
one-sided filter. This theorem does not identify chosen jet boxes by
definition, or assert that single-sheet ends are bifurcate ends. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd PairedGeometry SwitchedFlux EMClassification.PairedFlux RestHarmonic Recovery ChartCovariance C30RSeatEnds
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 0
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem with_one_specified_original_ADM_receipt_each_actual_R20_double_edge_has_its_registered_current_and_one_sided_limit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ) (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet) (both:l.val.point∈H.HplusClosed∩H.HminusClosed) (θ:ℝ):
    let p:=l.val.point
    let χ:=extChartAt STModel p
    let z:=χ p
    let α:=A.a⁻¹
    let ap:=inv_pos.mpr A.a0
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion reg A.orientation
    let ar:=fun q=>α*A.electric q
    let br:=fun q=>α*A.magnetic q
    let Fθ:=actualRecoveryUnrotateTensor H.F (actualOrientedDual A.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Dθ:=actualOrientedDual A.orientation H.g Fθ
    let KR:=knActualPhysicalCorrectedRealTwo H' o' ar br
    let KI:=actualCorrectedTwistTwo H' o' ar br
    ∃mark:H.ActualDoubleAxisMark l.val, mark.room.samePhysicalRegularMaximalSectionMarkedFaceRead mark.side ∧
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (U Φ:E→ℂ) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ 𝓝[mark.side] p=𝓝[side] p ∧ l.val.germ=𝓝[side] p ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<(D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧
      (∀y∈W,1/4<(U y).re ∧ (1/2:ℝ)<1-(-(α^2*H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y))))) ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ Φ W ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>B y i j) W ∧
        ContDiffOn ℝ ∞ (fun y=>L y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>Li y i j) W) ∧
      (∀ᶠ q in 𝓝 p,q∈side → χ q∈W →
        U (χ q)=(1-knActualRawPhysicalMarkedErnst H A q)/2 ∧
        Φ (χ q)=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H A q ∧
        F (χ q)=coordTensor Fθ p (χ q) ∧ B (χ q)=coordTensor Dθ p (χ q) ∧
        L (χ q)=coordTensor KR p (χ q) ∧
        Li (χ q)=coordTensor KI p (χ q)) ∧
      CanonicalConormalSectionLaw H p D α (U z) (Φ z) ![F,B,L,Li] ∧
      OneSidedPhysicalScalarLaw H p D α (U z) (Φ z) ![F,B,L,Li] := by
  intro p χ z α ap H' reg o' ar br Fθ Dθ KR KI
  obtain ⟨mark,read⟩:=original_corner_label_on_the_same_end_has_real_geometric_and_flux_traces R l both
  obtain ⟨D,side,W,U,Φ,F,B,L,Li,os,pc,sub,germ,tag,ow,pw,tar,price,us,ps,sm,raw,law⟩:=
    original_registered_face_owns_the_switched_zero_trace_for_every_genuine_horizontal_section H A l.val both.1 both.2 θ
  exact ⟨mark,read,D,side,W,U,Φ,F,B,L,Li,os,pc,sub,mark.germ.symm.trans germ,germ,tag,ow,pw,tar,price,us,ps,sm,raw,law,
    one_sided_scalar_from_same_canonical_conormal _ _ _ _ _ _ _ law⟩

#print axioms with_one_specified_original_ADM_receipt_each_actual_R20_double_edge_has_its_registered_current_and_one_sided_limit
end
end EMClassification.Tod3.C30RSeatFlux
