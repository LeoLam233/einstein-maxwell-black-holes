import C30RSeatSpin.OriginalPhysicalAllActualFiniteRoomsMakeOneOriginalAttachedSignedCrossingAtlasR2
import C30RSeatSpin.OriginalPhysicalTheSameAttachedRegularFiniteDoubleProducesAllItsOwnMeasuredAmbientTopologyR3

/-! Hausdorffness, countability and compactness are for the chosen
physical attachment itself, before constructing its measured Gauss
atlas. No second regular collar, attachment or normalization is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace SpinEnd Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_actual_regular_attachment_has_its_own_hausdorff_countable_space_and_compact_zero_face
    {Q I Ω:Type*}[TopologicalSpace Q][T2Space Q][SecondCountableTopology Q][Fintype I]
    [TopologicalSpace Ω][CompactSpace Ω]
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)][∀i,T2Space (Y i)][∀i,CompactSpace (Y i)]
    [∀i,ChartedSpace (ℝ×ℝ) (Y i)]
    (W:∀i,ActualTopologicalProductCollar Q (Y i))
    (sep:Pairwise fun i j=>Disjoint ((W i).U:Set Q) ((W j).U:Set Q))
    (ang:∀i,Y i≃ₜΩ)(a:I→ℝ)(ap:∀i,0<a i)(small:∀i,2*a i<Real.exp (-(W i).lower)):
    let U:=fun i=>(W i).U
    let L:=fun i=>Real.exp (-(W i).lower)
    let charts:=fun i=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (W i)
    let D:=theSameActualRegularFiniteFaceAttachment U L charts sep
    let V:=fun i=>range (D.collar i)
    let room (i:I):V i≃ₜY i×Ico (0:ℝ) (L i):=(D.collar_openEmbedding i).isEmbedding.toHomeomorph.symm
    let orig (i:I):V i≃ₜΩ×Ico (0:ℝ) (L i):=(room i).trans ((ang i).prodCongr (Homeomorph.refl _))
    let b:=actualSpinOriginalFiniteCompactBoundaryHeight V L a orig
    let X:=ActualSpinCompactHeightDouble b
    T2Space D.Space ∧ T2Space X ∧ SecondCountableTopology X ∧
    Continuous b ∧ (∀x,0≤b x) ∧ IsCompact {x|b x=0} ∧ (∀x,b x=0↔x∉range D.old):=by
  classical
  intro U L charts D V room orig b X
  have lp(i:I):0<L i:=Real.exp_pos _
  have closed(i:I):∃d:ℝ,0<d ∧ ∀x:ℝ,0<x→x<d→
      IsClosed {q:Q|∃h:q∈U i,((charts i) ⟨q,h⟩).2.val≤x}:=by
    refine ⟨L i,lp i,?_⟩
    intro x xp xl
    have ht:(W i).lower< -Real.log x:=by
      have ct:=Real.exp_lt_exp.mp (show Real.exp (Real.log x)<L i by rw [Real.exp_log xp]; exact xl)
      linarith only [ct]
    have close:=(W i).closedTail (-Real.log x) ht
    have eq:{q:Q|∃h:q∈U i,(charts i ⟨q,h⟩).2.val≤x}=
        {q:Q|∃h:q∈U i,-Real.log x≤((W i).coordinates ⟨q,h⟩).2.val}:=by
      ext q
      constructor
      · rintro ⟨hq,h⟩
        change Real.exp (-((W i).coordinates ⟨q,hq⟩).2.val)≤x at h
        have e:=Real.exp_le_exp.mp (show Real.exp (-((W i).coordinates ⟨q,hq⟩).2.val)≤Real.exp (Real.log x) by rwa [Real.exp_log xp])
        exact ⟨hq,by linarith only [e]⟩
      · rintro ⟨hq,h⟩
        refine ⟨hq,?_⟩
        change Real.exp (-((W i).coordinates ⟨q,hq⟩).2.val)≤x
        rw [←Real.exp_log xp]
        exact Real.exp_le_exp.mpr (by linarith only [h])
    rwa [eq]
  letI : T2Space D.Space:=
    the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff
      U L lp charts sep closed
  letI (i:I):SecondCountableTopology (Y i):=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=Y i)
  letI (i:I):SecondCountableTopology (OriginalRegularFiniteWindow (Y i) (L i)):=inferInstance
  letI : SecondCountableTopology D.Space:=D.secondCountableOfActualOldAndMarkedFiniteWindows
  letI : T2Space X:=inferInstanceAs (T2Space (ActualSpinCompactHeightDouble b))
  have inclusion : IsEmbedding (Subtype.val : X→D.Space×ℝ) := IsEmbedding.subtypeVal
  letI : SecondCountableTopology X:=inclusion.secondCountableTopology
  obtain ⟨bc,bn,C,face,_,_,_⟩:=
    the_same_actual_finite_gravity_angular_attachment_supplies_the_single_original_boundary_height_and_an_exact_positive_half_orbit_reader
      U L a lp ap small charts sep ang closed
  exact ⟨inferInstance,inferInstance,inferInstance,bc,bn,C,face⟩

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_actual_regular_attachment_has_its_own_hausdorff_countable_space_and_compact_zero_face
