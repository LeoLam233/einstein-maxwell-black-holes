import TOD2_FORWARD_KN_ACTUAL_EVERY_ORIGINAL_MARKED_BIFURCATING_HORIZON_CORNER_PRODUCES_ITS_SMOOTH_AMBIENT_REPRESENTATIVES_OF_THE_THREE_ACTUAL_ERNST_POTENTIALS_ON_THE_SAME_PHYSICAL_EXTERIOR_SIDE_M103
import TOD2_FORWARD_KN_ACTUAL_ALL_FOUR_ORIGINAL_FARADAY_AND_KOMAR_TWO_TENSORS_HAVE_SMOOTH_WRITTEN_REPRESENTATIVES_ON_THE_FULL_ORIGINAL_CHART_INCLUDING_THE_FACE_WITHOUT_DIVIDING_BY_THE_STATIONARY_FIELD_M103
import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_COMPLEX_KILLING_FIELD_IN_EVERY_HODGE_POSITIVE_SOURCE_BOX_IS_THE_PULLBACK_OF_ONE_PAIR_OF_GENUINE_ORIGINAL_SPACETIME_TENSORS_INCLUDING_THEIR_TWIST_M91
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_marked_chamber_not_only_continues_the_physical_corrected_Faraday_and_Killing_pair_from_one_exterior_side_but_remembers_their_explicit_ambient_formulas_at_the_true_bifurcation_itself
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    {p:M} (D:H.OriginalOneSideCornerJetBox p):
    let χ:=extChartAt STModel p
    let K:=actualOriginalKillingTensor H
    ∃(side:Set M) (W:Set E) (ε:ℝ) (u b t:E→ℝ) (F Df L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ χ p∈W ∧ W⊆χ.target ∧ (ε=1 ∨ ε= -1) ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ b W ∧ ContDiffOn ℝ ∞ t W ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) W ∧ ContDiffOn ℝ ∞ (fun z=>Df z i j) W ∧
        ContDiffOn ℝ ∞ (fun z=>L z i j) W ∧ ContDiffOn ℝ ∞ (fun z=>Li z i j) W) ∧
      (∀z∈W∩χ.symm ⁻¹' side,u z=A.electric (χ.symm z) ∧ b z=A.magnetic (χ.symm z) ∧
        t z=A.twist (χ.symm z) ∧ A.orientation.sign p z=ε ∧
        F z=coordTensor H.F p z ∧ Df z=coordTensor (actualOrientedDual A.orientation H.g H.F) p z ∧
        L z=coordTensor (knActualPhysicalCorrectedRealTwo H A.orientation A.electric A.magnetic) p z ∧
        Li z=coordTensor (actualCorrectedTwistTwo H A.orientation A.electric A.magnetic) p z) ∧
      (∀z,F z=coordTensor H.F p z ∧ Df z=writtenFixedHodge (coordTensor H.g p) (coordTensor H.F p) ε z) ∧
      (∀ z i j,L z i j=coordTensor K p z i j-2*(u z*F z i j+b z*Df z i j) ∧
        Li z i j=writtenFixedHodge (coordTensor H.g p) (coordTensor K p) ε z i j-2*(u z*Df z i j-b z*F z i j)):=by
  intro χ K
  obtain ⟨side,W,ε,u,b,t,os,ps,sub,tag,oW,qW,chart,sign,su,sb,st,eu,eb,et,sgn⟩:=
    kn_actual_every_one_sided_physical_corner_of_the_same_original_ADM_data_has_its_own_three_ambient_smooth_face_potentials_and_one_unchanged_spacetime_Hodge_sign_on_the_specified_true_exterior_germ H A D
  let G:=coordTensor H.g p
  let F:=coordTensor H.F p
  let Df:=writtenFixedHodge G F ε
  let DK:=writtenFixedHodge G (coordTensor K p) ε
  let L:Cov2:=fun z i j=>coordTensor K p z i j-2*(u z*F z i j+b z*Df z i j)
  let Li:Cov2:=fun z i j=>DK z i j-2*(u z*Df z i j-b z*F z i j)
  obtain ⟨fs,ds,ks,dks⟩:=kn_actual_the_complete_uncontracted_original_Faraday_and_Komar_two_forms_and_both_of_their_fixed_local_Hodge_duals_are_smooth_in_every_pair_of_slots_at_every_original_physical_event H p ε
  refine ⟨side,W,ε,u,b,t,F,Df,L,Li,os,ps,sub,tag,oW,qW,chart,sign,su,sb,st,?_,?_,fun _=>⟨rfl,rfl⟩,fun _ _ _=>⟨rfl,rfl⟩⟩
  · intro i j
    have sf:ContDiffOn ℝ ∞ (fun z=>F z i j) W:=(fs i j).mono chart
    have sd:ContDiffOn ℝ ∞ (fun z=>Df z i j) W:=(ds i j).mono chart
    exact ⟨sf,sd,((ks i j).mono chart).sub (contDiffOn_const.mul ((su.mul sf).add (sb.mul sd))),
      ((dks i j).mono chart).sub (contDiffOn_const.mul ((su.mul sd).sub (sb.mul sf)))⟩
  · intro z hz
    have dual(B:MetricField M):
        coordTensor (actualOrientedDual A.orientation H.g B) p z=writtenFixedHodge G (coordTensor B p) ε z:=by
      ext i j
      rw [actualOrientedDual_chart_receipt A.orientation H.g B H.lorentz p z (chart hz.1) (sub hz.2) i j,sgn z hz]
      rfl
    refine ⟨eu hz,eb hz,et hz,sgn z hz,rfl,(dual H.F).symm,?_,?_⟩
    · funext i j
      change coordTensor K p z i j-2*(u z*F z i j+b z*Df z i j)=
        coordTensor K p z i j-2*(A.electric (χ.symm z)*F z i j+A.magnetic (χ.symm z)*coordTensor (actualOrientedDual A.orientation H.g H.F) p z i j)
      rw [eu hz,eb hz,dual H.F]
      rfl
    · funext i j
      change DK z i j-2*(u z*Df z i j-b z*F z i j)=
        coordTensor (actualOrientedDual A.orientation H.g K) p z i j-2*(A.electric (χ.symm z)*coordTensor (actualOrientedDual A.orientation H.g H.F) p z i j-A.magnetic (χ.symm z)*F z i j)
      rw [eu hz,eb hz,dual H.F,dual K]
      rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_marked_chamber_not_only_continues_the_physical_corrected_Faraday_and_Killing_pair_from_one_exterior_side_but_remembers_their_explicit_ambient_formulas_at_the_true_bifurcation_itself
