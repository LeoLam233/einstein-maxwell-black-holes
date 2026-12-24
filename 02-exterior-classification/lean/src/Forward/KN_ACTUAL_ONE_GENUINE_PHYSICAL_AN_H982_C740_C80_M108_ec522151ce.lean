import TOD2_FORWARD_KN_ACTUAL_THE_BIFURCATING_CHAMBER_OF_THE_ORIGINAL_ADM_CLOCK_HAS_THE_ACTUAL_RETIMED_UNCONTRACTED_COMPLEX_KOMAR_AND_FARADAY_TENSORS_AS_SMOOTH_ONE_SIDED_FIELDS_AT_THE_IDENTICAL_EDGE_M106
import TOD2_FORWARD_KN_ACTUAL_EVERY_GIVEN_ORIGINAL_BIFURCATION_ROOM_RETURNS_ITS_ACTUAL_SMOOTH_ERNST_AND_CHARGE_AND_INVERSE_GAUSS_MASS_WITHOUT_A_STATIONARY_SQUARE_OR_BOUNDARY_DATA_ASSUMPTION_M103
import TOD2_FORWARD_KN_ACTUAL_EVERY_TRUE_FARADAY_PHASE_HAS_ITS_COMPANION_IN_THE_SPECIFIED_ORIGINAL_HODGE_ORIENTATION_ON_THE_WHOLE_REGULAR_EXTERIOR_AND_EVERY_MARKED_COMPACT_EDGE_CHART_M106
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

def knActualFiniteFaceComplexWritten (R I:Cov2) (z:E) (i j:Ix4):ℂ:=
  (R z i j:ℂ)+Complex.I*(I z i j:ℂ)

variable [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_one_genuine_selected_physical_double_face_from_the_same_ADM_input_simultaneously_carries_the_marked_Ernst_charge_phased_Faraday_and_normalized_corrected_Killing_tensors_as_smooth_ambient_one_sided_representatives
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    {p:M} (D:H.OriginalOneSideCornerJetBox p) (θ:ℝ):
    let χ:=extChartAt STModel p
    let α:=A.a⁻¹
    let ap:=inv_pos.mpr A.a0
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let eqD:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion eqD A.orientation
    let a:=fun z=>α*A.electric z
    let b:=fun z=>α*A.magnetic z
    let Fθ:=actualRecoveryUnrotateTensor H.F (actualOrientedDual A.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Dθ:=actualOrientedDual A.orientation H.g Fθ
    let KR:=knActualPhysicalCorrectedRealTwo H' o' a b
    let KI:=actualCorrectedTwistTwo H' o' a b
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let f:=fun z:E=> -(α^2*H.g (χ.symm z) (H.T (χ.symm z)) (H.T (χ.symm z)))
    ∃(side:Set M) (W:Set E) (U Φ:E→ℂ) (Fin Kin:E→Ix4→Ix4→ℂ),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ χ p∈W ∧ W⊆χ.target ∧ (∀z∈W,1/4<(U z).re ∧ (1/2:ℝ)<1-f z) ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ Φ W ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>Fin z i j) W ∧ ContDiffOn ℝ ∞ (fun z=>Kin z i j) W) ∧
      ∀ᶠ q in 𝓝 p,q∈side → χ q∈W → U (χ q)=(1-knActualRawPhysicalMarkedErnst H A q)/2 ∧
        Φ (χ q)=c*knActualOriginalCoulombPotentialAt H A q ∧
        (∀i j,Fin (χ q) i j=knActualFiniteFaceComplexWritten (coordTensor Fθ p) (coordTensor Dθ p) (χ q) i j ∧
               Kin (χ q) i j=knActualFiniteFaceComplexWritten (coordTensor KR p) (coordTensor KI p) (χ q) i j):=by
  intro χ α ap H' eqD o' a b Fθ Dθ KR KI c f
  obtain ⟨side,V,U,Φ,os,pc,sub,tag,oV,pV,tV,ineq,us,ps,_,_,pot⟩:=
    kn_actual_each_original_physical_bifurcation_side_from_the_same_raw_input_and_its_own_corner_room_has_smooth_true_Ernst_denominator_charge_quotient_and_mass_reciprocal_without_a_boundary_sign_or_value_register H A D c
  obtain ⟨side',R,ε,F,Df,L,Li,_,_,_,tag',oR,pR,_,_,field,read⟩:=
    kn_actual_the_same_true_original_bifurcating_chamber_admits_smooth_representatives_of_every_uncontracted_electromagnetic_and_complex_Komar_slot_at_the_positive_original_ADM_generator_without_using_a_clock_across_the_face H A D α ap
  let W:=V∩R
  let U1:Cov2:=fun z i j=>Real.cos θ*F z i j-Real.sin θ*Df z i j
  let U2:Cov2:=fun z i j=>Real.sin θ*F z i j+Real.cos θ*Df z i j
  let Fin:=knActualFiniteFaceComplexWritten U1 U2
  let Kin:=knActualFiniteFaceComplexWritten L Li
  have smoothComplex(B₀ B₁:Cov2) (i j:Ix4)
      (u:ContDiffOn ℝ ∞ (fun z=>B₀ z i j) W) (v:ContDiffOn ℝ ∞ (fun z=>B₁ z i j) W):
      ContDiffOn ℝ ∞ (fun z=>knActualFiniteFaceComplexWritten B₀ B₁ z i j) W:=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn u).add (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn v))
  refine ⟨side,W,U,Φ,Fin,Kin,os,pc,sub,tag,oV.inter oR,⟨pV,pR⟩,Set.Subset.trans inter_subset_left tV,
    (fun z hz=>ineq z hz.1),us.mono inter_subset_left,ps.mono inter_subset_left,?_,?_⟩
  · intro i j
    obtain ⟨sf,sd,sl,si⟩:=field i j
    have f₀:=sf.mono (show W⊆R from inter_subset_right)
    have d₀:=sd.mono (show W⊆R from inter_subset_right)
    exact ⟨smoothComplex U1 U2 i j ((contDiffOn_const.mul f₀).sub (contDiffOn_const.mul d₀))
      ((contDiffOn_const.mul f₀).add (contDiffOn_const.mul d₀)),
      smoothComplex L Li i j (sl.mono inter_subset_right) (si.mono inter_subset_right)⟩
  · have origNear:χ.source∈𝓝 p:=(show IsOpen χ.source from isOpen_extChartAt_source p).mem_nhds (show p∈χ.source from mem_extChartAt_source p)
    filter_upwards [tag,tag',origNear] with q ha hb hq
    intro h w
    have back:χ.symm (χ q)=q:=χ.left_inv hq
    have reg:χ.symm (χ q)∈side:=back.symm ▸ h
    have reg':χ.symm (χ q)∈side':=back.symm ▸ (hb.mpr (ha.mp h))
    obtain ⟨Uval,Φval⟩:=pot (χ q) ⟨w.1,reg⟩
    change U (χ q)=(1-knActualRawPhysicalMarkedErnst H A (χ.symm (χ q)))/2 at Uval
    change Φ (χ q)=c*knActualOriginalCoulombPotentialAt H A (χ.symm (χ q)) at Φval
    rw [back] at Uval Φval
    obtain ⟨_,ef,ed,el,ei⟩:=read (χ q) ⟨w.2,reg'⟩
    change F (χ q)=coordTensor H.F p (χ q) at ef
    change Df (χ q)=coordTensor (actualOrientedDual A.orientation H.g H.F) p (χ q) at ed
    obtain ⟨pf,pd⟩:=kn_actual_the_genuine_Faraday_and_Hodge_pair_after_any_constant_charge_phase_is_the_explicit_real_two_by_two_rotation_in_the_specified_original_orientation_not_an_existential_dual H A.orientation θ p (χ q) (tV w.1) (sub reg)
    refine ⟨Uval,Φval,?_⟩
    intro i j
    constructor
    · change ((Real.cos θ*F (χ q) i j-Real.sin θ*Df (χ q) i j:ℝ):ℂ)+Complex.I*((Real.sin θ*F (χ q) i j+Real.cos θ*Df (χ q) i j:ℝ):ℂ)=_
      rw [ef,ed];change _=((coordTensor Fθ p (χ q) i j:ℝ):ℂ)+Complex.I*((coordTensor Dθ p (χ q) i j:ℝ):ℂ)
      rw [pf,pd]
    · change ((L (χ q) i j:ℝ):ℂ)+Complex.I*((Li (χ q) i j:ℝ):ℂ)=_
      rw [el,ei];rfl
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_genuine_selected_physical_double_face_from_the_same_ADM_input_simultaneously_carries_the_marked_Ernst_charge_phased_Faraday_and_normalized_corrected_Killing_tensors_as_smooth_ambient_one_sided_representatives
