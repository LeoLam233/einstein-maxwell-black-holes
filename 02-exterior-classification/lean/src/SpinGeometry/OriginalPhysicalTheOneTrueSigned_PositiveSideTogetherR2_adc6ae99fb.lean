import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteSpacetimePotentialsPayTheLiteralProjectiveDivisorsOnItsOneTrueSpatialGraphR2
import C30RSeatSpin.OriginalPhysicalTheSameSignedFourOriginalTensorsProduceTheirActualSmoothFiniteInwardFormsAndKillingCovectorR2
import C30RSeatSpin.OriginalPhysicalTheSameFourPhaseAndADMCorrectionsPreserveLiteralAlternationAndTheExactRawSeamSpanR2

/-! Every row is composed with the same actual signed graph. The positive
side uses the original spacetime writer and its actual differential, not
an independently supplied spatial field or a second phase. At a virtual
foot the extensions only assert statements in the signed coordinate room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 Recovery SpinClifford RestHarmonic ChartCovariance SpinEnd
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_signed_finite_end_graph_owns_its_smooth_inward_Dirac_rows_and_their_same_original_physical_four_inputs_and_has_no_new_mixed_seam_row
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (θ:ℝ)
    (Ω A:Set SpaceTimeModel) (oo:IsOpen Ω) (O:Set SpaceModel) (o:IsOpen O) (p:SpaceModel) (hp:p∈O)
    (X:SpaceTimeModel→M) (Z:SpaceModel→SpaceTimeModel)
    (zs:ContDiffOn ℝ ∞ Z O) (into:MapsTo Z O Ω)
    (g:SpaceTimeModel→ChartBilinear) (v:SpaceTimeModel→SpaceTimeModel)
    (e b ψ:SpaceTimeModel→ℝ) (F:Ix4→SpaceTimeModel→ChartBilinear)
    (gs:ContDiffOn ℝ ∞ g Ω) (vs:ContDiffOn ℝ ∞ v Ω)
    (es:ContDiffOn ℝ ∞ e Ω) (bs:ContDiffOn ℝ ∞ b Ω) (ts:ContDiffOn ℝ ∞ ψ Ω)
    (Fs:∀i,ContDiffOn ℝ ∞ (F i) Ω)
    (alt:∀z∈Ω,∀i a c,F i z a c= -F i z c a)
    (foot:0≤g (Z p) (v (Z p)) (v (Z p)))
    (inside:∀z∈Ω∩A,X z∈H.outside)
    (gread:∀z∈Ω∩A,g z (v z) (v z)=H.g (X z) (H.T (X z)) (H.T (X z)))
    (pot:∀z∈Ω∩A,e z=D.electric (X z) ∧ b z=D.magnetic (X z) ∧ ψ z=D.twist (X z))
    (read:∀z∈Ω∩A,∀i a c,
      let K:=actualOriginalKillingTensor H
      let raw:Ix4→ChartBilinear:=
        ![H.F (X z),actualOrientedDual D.orientation H.g H.F (X z),
          K (X z),actualOrientedDual D.orientation H.g K (X z)]
      let dX:=mfderiv STModel STModel X z
      F i z a c=raw i (dX a) (dX c)) :
    let α:=D.a⁻¹
    let B:=g∘Z
    let T:=fun y=>α • v (Z y)
    let J:=fderiv ℝ Z
    let f:=fun z=> -(α^2*g z (v z) (v z))
    let U:=fun y=>knActualSmoothFiniteFaceUntransformedU α (f (Z y)) (e (Z y)) (b (Z y)) (ψ (Z y))
    let Φ:=fun y=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge α (e (Z y)) (b (Z y))
    let q:=fun y=>1+B y (T y) (T y)
    let L:=fun y i=>knActualPhysicalClockFreeHorizontalFaceRank (B y) (T y) (J y (endUnitAxis i))
    let C:=fun (i:Ix4) y=>actualFiniteSignedPhaseAndADMCorrectedInputs (fun k=>F k (Z y)) α θ (e (Z y)) (b (Z y)) i
    let omegaRow:=fun y i j=>∑ k:Ix4,
      actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U y) (Φ y) (q y) k*C k y (L y i) (L y j)
    let β:=fun y i j=>trueFinitePairedElectricFormValue (U y) (Φ y) (q y) (fun k=>C k y) (L y i) (L y j)
    let w:=fun y i=>B y (T y) (J y (endUnitAxis i))/q y
    ∃ W:Set SpaceModel,IsOpen W ∧ p∈W ∧ W⊆O ∧
      (∀y∈W,(1/2:ℝ)<q y ∧ (1/4:ℝ)<(U y).re ∧ U y≠0) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>omegaRow y i j) W) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>β y i j) W) ∧
      (∀i,ContDiffOn ℝ ∞ (fun y=>w y i) W) ∧
      (∀y∈W,∀i j,β y i j= -β y j i) ∧
      (∀y∈W∩Z⁻¹' A,U y=(1-knActualRawPhysicalMarkedErnst H D (X (Z y)))/2 ∧
        Φ y=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D (X (Z y)) ∧
        ∀i a c,C i y a c=actualSameFinalOriginalFourPhysicalFormSlots H D θ (X (Z y)) i
          (mfderiv STModel STModel X (Z y) a) (mfderiv STModel STModel X (Z y) c)) ∧
      ∀y∈W,∀i j,(∀k,F k (Z y) (L y i) (L y j)=0) → omegaRow y i j=0 ∧ β y i j=0 := by
  classical
  intro α B T J f U Φ q L C omegaRow β w
  let P:=Z⁻¹' A
  have physical (y:SpaceModel) (hy:y∈O∩P) : Z y∈Ω∩A := ⟨into hy.1,hy.2⟩
  have rawRead (y:SpaceModel) (hy:y∈O∩P) :
      g (Z y) (v (Z y)) (v (Z y))=H.g (X (Z y)) (H.T (X (Z y))) (H.T (X (Z y))) ∧
      e (Z y)=D.electric (X (Z y)) ∧ b (Z y)=D.magnetic (X (Z y)) ∧ ψ (Z y)=D.twist (X (Z y)) :=
    ⟨gread (Z y) (physical y hy),pot (Z y) (physical y hy)⟩
  obtain ⟨W,Wo,pW,sub,positive,Us,Ps,_,_,Up⟩:=
    the_original_signed_finite_spacetime_clock_and_its_actual_three_potentials_supply_the_same_projective_denominators_on_the_true_spatial_graph
      H D Ω oo O P o p hp Z zs into g v e b ψ gs vs es bs ts foot θ (X∘Z) rawRead
  have Bsm : ContDiffOn ℝ ∞ B W := (gs.comp zs into).mono sub
  have Tsm : ContDiffOn ℝ ∞ T W :=
    (contDiffOn_const (c:=α)).smul ((vs.comp zs into).mono sub)
  have Jsm : ContDiffOn ℝ ∞ J W := (zs.fderiv_of_isOpen o (by simp)).mono sub
  have FsZ (i:Ix4) : ContDiffOn ℝ ∞ (fun y=>F i (Z y)) W := ((Fs i).comp zs into).mono sub
  have esZ : ContDiffOn ℝ ∞ (fun y=>e (Z y)) W := (es.comp zs into).mono sub
  have bsZ : ContDiffOn ℝ ∞ (fun y=>b (Z y)) W := (bs.comp zs into).mono sub
  have Pside (y:SpaceModel) (hy:y∈W∩P) : Z y∈Ω∩A := physical y ⟨sub hy.1,hy.2⟩
  obtain ⟨Cs,Cp⟩ :=
    the_same_signed_room_of_the_original_end_has_the_true_rotated_and_ADM_corrected_four_finite_Dirac_inputs H D θ W P
      (X∘Z) (fun y=>mfderiv STModel STModel X (Z y)) (fun i y=>F i (Z y)) (e∘Z) (b∘Z)
      FsZ esZ bsZ (fun y hy=>inside (Z y) (Pside y hy))
      (fun y hy=>⟨(pot (Z y) (Pside y hy)).1,(pot (Z y) (Pside y hy)).2.1⟩)
      (fun y hy=>read (Z y) (Pside y hy))
  have Ca (y:SpaceModel) (hy:y∈W) (i:Ix4) (a c:SpaceTimeModel) : C i y a c= -C i y c a :=
    the_same_original_alternating_four_raw_slots_remain_alternating_in_their_true_phase_and_clock
      (fun k=>F k (Z y)) α θ (e (Z y)) (b (Z y)) (alt (Z y) (into (sub hy))) i a c
  obtain ⟨omegaRows,βs,ws,βa⟩ :=
    the_original_signed_finite_fields_and_the_true_graph_jet_give_smooth_inward_form_and_covector_rows_in_their_own_room
      W B T J C U Φ Bsm Tsm Jsm Cs Us Ps (fun y hy=>(positive y hy).2.2)
      (fun y hy=>ne_of_gt (lt_trans (by norm_num : (0:ℝ)<1/2) (positive y hy).1)) Ca
  refine ⟨W,Wo,pW,sub,positive,omegaRows,βs,ws,βa,?_,?_⟩
  · intro y hy
    exact ⟨(Up y hy).1,(Up y hy).2,Cp y hy⟩
  · intro y _ i j mixed
    have no (k:Ix4):C k y (L y i) (L y j)=0 := by
      change actualFiniteSignedPhaseAndADMCorrectedInputs (fun l=>F l (Z y)) α θ (e (Z y)) (b (Z y)) k (L y i) (L y j)=0
      rw [the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms]
      apply Finset.sum_eq_zero
      intro l _
      rw [mixed l,mul_zero]
    constructor
    · change (∑ k:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U y) (Φ y) (q y) k*C k y (L y i) (L y j))=0
      apply Finset.sum_eq_zero
      intro k _
      rw [no k,mul_zero]
    · change trueFinitePairedElectricFormValue (U y) (Φ y) (q y) (fun k=>C k y) (L y i) (L y j)=0
      unfold trueFinitePairedElectricFormValue
      simp only [no,mul_zero,Finset.sum_const_zero,add_zero,sub_zero]

#print axioms the_actual_signed_finite_end_graph_owns_its_smooth_inward_Dirac_rows_and_their_same_original_physical_four_inputs_and_has_no_new_mixed_seam_row
end
end EMClassification.Tod3.C30RSeatFlux
