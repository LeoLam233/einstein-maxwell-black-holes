import C30RSeatSpin.OriginalPhysicalTheSameMatchedTemporalClockKeepsItsActualADMCartesianWriterAtZeroOnTheWholeLateOriginalEndR2
import C30RSeatSpin.OriginalPhysicalTheSameMatchedClockBookTrimsOnlyItsOuterLogRoomToTheActualLateCartesianDomainR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q"=>OrbitSpace H.flow H.outside

set_option maxHeartbeats 0 in
/-- Use the original global time to trim only the outer room until
its entire Cartesian witness is the actual zero section of the
matched product. The original two total harmonic and polar readers
and all physical inner rooms and cuts are unaltered. -/
theorem c30rTod5_the_same_original_matched_product_uses_its_harmonic_cartesian_writer_as_its_real_zero_cut_after_a_single_outer_restriction
    {I:Type*}[Finite I]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
    (C:ActualGraphNativeLogClockCollars Q (Option I))
    (e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)
    (B a:ℝ)(Bp:0<B)
    (native:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k e B)
    (et:e.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere))
    (os:(C.room none:Set Q)=e.source)(od:C.depth none=fun q=>(e q).1)
    (rad:∀q∈e.source,(e q).1=Real.log ‖k q‖ ∧ (e q).2.val=‖k q‖⁻¹ • k q)
    (smF:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ e e.source)
    (smI:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ e.symm e.target)
    (read:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (time:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈C.above none a→
      T=ᶠ[𝓝 p.val]c30rTod5OriginalADMAffineClock adm)
    (sa:N.a=adm.a)(sm:N.m=adm.m)(si:∀z,N.A.inverseChart z=adm.A.inverseChart z):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃ (C':ActualGraphNativeLogClockCollars Q (Option I))
      (e':OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (k':OpenPartialHomeomorph Q SpaceModel)(B':ℝ),
      B<B' ∧ (C'.room none:Set Q)=e'.source ∧ C'.depth none=(fun q=>(e' q).1) ∧
      e'.target=Ioi (Real.log B')×ˢ(univ:Set ActualEndUnitSphere) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ e' e'.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ e'.symm e'.target ∧
      (∀q∈e'.source,(e' q).1=Real.log ‖k' q‖ ∧ (e' q).2.val=‖k' q‖⁻¹ • k' q) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k' e' B' ∧
      (∀i:I,C'.room (some i)=C.room (some i) ∧ C'.start (some i)=C.start (some i) ∧
        C'.depth (some i)=C.depth (some i)) ∧
      (k':Q→SpaceModel)=(k:Q→SpaceModel) ∧
      (k'.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q) ∧
      (e':Q→ℝ×ActualEndUnitSphere)=(e:Q→ℝ×ActualEndUnitSphere) ∧
      (e'.symm:ℝ×ActualEndUnitSphere→Q)=(e.symm:ℝ×ActualEndUnitSphere→Q):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨r,K,rN,Br,ks,kt,kF,kI,sF,sI,cut⟩ :=
    actual_the_same_matched_original_clock_keeps_its_harmonic_ADM_writer_as_the_true_zero_section_on_an_entire_late_round_annulus
      adm N T C e k B a native os od (fun q h=>(rad q h).1) read time sa sm si
  let R:=max r N.cutRadius
  let b:=R+1
  have Rr:r≤R:=le_max_left _ _ 
  have RN:N.cutRadius≤R:=le_max_right _ _
  have Rb:R<b:=lt_add_one _
  have Bb:B<b:=Br.trans (Rr.trans_lt Rb)
  let U:Set SpaceModel:={y|R<‖y‖}
  have Uo:IsOpen U:=isOpen_lt continuous_const continuous_norm
  let K' := (K.symm.restrOpen U Uo).symm
  have KT:K'.target={y|R<‖y‖}:=by
    ext y
    change (y∈K.target ∧ R<‖y‖) ↔ R<‖y‖
    rw [kt]
    exact ⟨And.right,fun h=>⟨Rr.trans_lt h,h⟩⟩
  have KS:K'.source={q|q∈k.source ∧ R<‖k q‖}:=by
    ext q
    change (q∈K.source ∧ R<‖K q‖) ↔ (q∈k.source ∧ R<‖k q‖)
    rw [ks,kF]
    change ((q∈k.source ∧ r<‖k q‖) ∧ R<‖k q‖) ↔ (q∈k.source ∧ R<‖k q‖)
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,Rr.trans_lt h.2⟩,h.2⟩⟩
  have KF:(K':Q→SpaceModel)=(k:Q→SpaceModel):=kF
  have KI:(K'.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q):=kI
  obtain ⟨_,_,_,_,_,oldS,_,_,_⟩ := native
  obtain ⟨C',e',reg,dep,inside,_,E't,E's,E'F,E'I,_⟩ :=
    the_same_matched_log_clock_book_keeps_all_inner_rooms_and_deep_cuts_when_only_its_outer_room_is_restricted_to_a_later_cartesian_radius
      C k e B b Bp Bb et oldS os od (fun q h=>(rad q h).1)
  have sub:e'.source⊆e.source:=by
    intro q h
    rw [E's] at h
    rw [oldS]
    exact ⟨h.1,Bb.trans h.2⟩
  have onto:e'.target⊆e.target:=by
    intro z h
    rw [E't] at h
    rw [et]
    exact ⟨(Real.log_lt_log Bp Bb).trans h.1,h.2⟩
  have ES:e'.source={q|q∈K'.source ∧ b<‖K' q‖}:=by
    rw [E's]
    ext q
    change (q∈k.source ∧ b<‖k q‖) ↔ (q∈K'.source ∧ b<‖K' q‖)
    rw [KS,KF]
    change (q∈k.source ∧ b<‖k q‖) ↔ ((q∈k.source ∧ R<‖k q‖) ∧ b<‖k q‖)
    exact ⟨fun h=>⟨⟨h.1,Rb.trans h.2⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
  have now:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N K' e' b:=by
    refine ⟨R,Rb,rN.trans Rr,RN,KT,ES,?_,?_,?_⟩
    · exact sF.mono (fun q h=>h.1)
    · exact sI.mono (fun q h=>h.1)
    · intro y hy
      exact (cut y hy.1).2.2.2
  refine ⟨C',e',K',b,Bb,reg,?_,E't,?_,?_,?_,now,?_,KF,KI,E'F,E'I⟩
  · rw [dep,od,E'F]
  · rw [E'F]
    exact smF.mono sub
  · rw [E'I]
    exact smI.mono onto
  · intro q h
    rw [E'F,KF]
    exact rad q (sub h)
  · intro i
    exact ⟨(inside i).1,(inside i).2,congrFun dep (some i)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_matched_product_uses_its_harmonic_cartesian_writer_as_its_real_zero_cut_after_a_single_outer_restriction
