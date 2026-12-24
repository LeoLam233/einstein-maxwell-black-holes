import TOD2_FORWARD_KN_ACTUAL_THE_VERY_SAME_ORIGINAL_SIDE_LABEL_HAS_THE_UNIFORM_ERNST_DENOMINATOR_AND_PHASED_COULOMB_AND_INVERSE_LOCAL_MASS_RIGHT_UP__H687953D582_M107
import TOD2_FORWARD_KN_ACTUAL_THE_SMOOTH_ORIGINAL_FARADAY_AND_CORRECTED_KILLING_REPRESENTATIVES_ON_THE_GENUINE_CHAMBER_EXTEND_BY_ONE_FIXED_PHYSICAL_C_H3882ED7389_M107
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.Recovery Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel
theorem ClassificationInput.kn_actual_one_original_separated_corner_label_in_its_very_same_physical_side_germ_and_sheet_wedge_pays_the_actual_Ernst_and_phase_potentials_as_well_as_all_four_native_mixed_rows
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (hP:l.point∈H.HplusClosed) (hM:l.point∈H.HminusClosed) (c:ℂ):
    let p:=l.point
    let χ:=extChartAt STModel p
    let z:=χ p
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<(D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      (∃(V:Set E) (U Φ:E→ℂ),IsOpen V ∧ z∈V ∧ V⊆χ.target ∧
        (∀y∈V,1/4<(U y).re ∧ (1/2:ℝ)<1-(-(A.a⁻¹^2*H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y))))) ∧
        ContDiffOn ℝ ∞ U V ∧ ContDiffOn ℝ ∞ Φ V ∧
        ∀ᶠ q in 𝓝 p,q∈side → U (χ q)=(1-knActualRawPhysicalMarkedErnst H A q)/2 ∧ Φ (χ q)=c*knActualOriginalCoulombPotentialAt H A q) ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>B y i j) W ∧
        ContDiffOn ℝ ∞ (fun y=>L y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>Li y i j) W) ∧
      (∀ᶠ q in 𝓝 p,q∈side → χ q∈W →
        F (χ q)=coordTensor H.F p (χ q) ∧ B (χ q)=coordTensor (actualOrientedDual A.orientation H.g H.F) p (χ q) ∧
        L (χ q)=coordTensor (knActualPhysicalCorrectedRealTwo H A.orientation A.electric A.magnetic) p (χ q) ∧
        Li (χ q)=coordTensor (actualCorrectedTwistTwo H A.orientation A.electric A.magnetic) p (χ q)) ∧
      let Y:=OriginalCornerTransversePlane D.axis
      let J:=fun v:Y=>z+D.frame (D.timeActualLip v,D.spatialActualLip v)
      writtenGenerator H.flow p z∈(fderiv ℝ J 0).range ∧
      (∀v:Y,v≠0→0<chartB (coordTensor H.g p) z (fderiv ℝ J 0 v) (fderiv ℝ J 0 v)) ∧
      ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:Y,
        let n:=D.nativeCornerSheetNullAxis h 0
        let v:=fderiv ℝ J 0 u
        chartB F z n v=0 ∧ chartB B z n v=0 ∧ chartB L z n v=0 ∧ chartB Li z n v=0:=by
  intro p χ z
  obtain ⟨D,side,os,pc,sub,germ,tag,potential,T,_,space,raw⟩:=
    H.kn_actual_one_marked_original_bifurcation_side_produces_its_actual_Ernst_charge_and_inverse_Gauss_mass_continuations_and_the_four_physical_zero_mixed_rows_and_true_tangential_stationary_field_of_the_identical_edge A c l hP hM
  obtain ⟨other,W,ε,a,b,ψ,F,B,L,Li,_,_,_,otag,ow,pw,wc,sign,_,_,_,smooth,values,phys,formula⟩:=
    kn_actual_the_genuine_marked_chamber_not_only_continues_the_physical_corrected_Faraday_and_Killing_pair_from_one_exterior_side_but_remembers_their_explicit_ambient_formulas_at_the_true_bifurcation_itself H A D
  refine ⟨D,side,W,F,B,L,Li,os,pc,sub,germ,tag,?_,ow,pw,wc,smooth,?_,T,space,?_⟩
  · obtain ⟨V,U,Φ,ov,pv,vc,price,us,fs,_,_,source⟩:=potential
    exact ⟨V,U,Φ,ov,pv,vc,price,us,fs,source⟩
  · have origNear:χ.source∈𝓝 p:=(show IsOpen χ.source from isOpen_extChartAt_source p).mem_nhds (show p∈χ.source from mem_extChartAt_source p)
    filter_upwards [tag,otag,origNear] with q t₁ t₂ src
    intro qs wq
    have back:χ.symm (χ q)=q:=χ.left_inv src
    have qo:χ.symm (χ q)∈other:=back.symm ▸ t₂.mpr (t₁.mp qs)
    obtain ⟨_,_,_,_,hv,hd,hk,hi⟩:=values (χ q) ⟨wq,qo⟩
    exact ⟨hv,hd,hk,hi⟩
  · intro h hh u
    let Y:=OriginalCornerTransversePlane D.axis
    let J:=fun v:Y=>z+D.frame (D.timeActualLip v,D.spatialActualLip v)
    let m:=D.nativeCornerSheetNullAxis h 0
    let v:=fderiv ℝ J 0 u
    let K:=actualOriginalKillingTensor H
    let DK:=writtenFixedHodge (coordTensor H.g p) (coordTensor K p) ε
    obtain ⟨hF,hB,hL,hD⟩:=raw ε sign h hh u
    have F0:chartB F z m v=0:=by
      simpa only [chartB_eval,(phys z).1] using (show chartB (coordTensor H.F p) z m v=0 from hF)
    have B0:chartB B z m v=0:=by
      simpa only [chartB_eval,(phys z).2] using (show chartB (writtenFixedHodge (coordTensor H.g p) (coordTensor H.F p) ε) z m v=0 from hB)
    have K0:chartB (coordTensor K p) z m v=0:=hL
    have D0:chartB DK z m v=0:=hD
    have eR(i j:Ix4):L z i j=coordTensor K p z i j-2*(a z*F z i j+b z*B z i j):=(formula z i j).1
    have eI(i j:Ix4):Li z i j=DK z i j-2*(a z*B z i j-b z*F z i j):=(formula z i j).2
    have kr:chartB L z m v=chartB (coordTensor K p) z m v-2*(a z*chartB F z m v+b z*chartB B z m v):=by
      simp only [chartB_eval,eR,Fin.sum_univ_succ]
      ring
    have ki:chartB Li z m v=chartB DK z m v-2*(a z*chartB B z m v-b z*chartB F z m v):=by
      simp only [chartB_eval,eI,Fin.sum_univ_succ]
      ring
    exact ⟨F0,B0,by rw [kr,K0,F0,B0];ring,by rw [ki,D0,B0,F0];ring⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.kn_actual_one_original_separated_corner_label_in_its_very_same_physical_side_germ_and_sheet_wedge_pays_the_actual_Ernst_and_phase_potentials_as_well_as_all_four_native_mixed_rows
