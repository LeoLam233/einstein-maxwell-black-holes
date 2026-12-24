import C30RSeatSpin.OriginalPhysicalTheSameMeasuredOldJacobiLapseIsTheAbsolutePhysicalKillingPairingOfAnyUnitNormalToThatVeryOldSectionR3
import C30RSeatSpin.OriginalPhysicalTheActualCofinalOldPressureMakesItsOwnUncutSectionSpacelikeForTheNativeADMMassBookR3
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86

/-! M86 uses the *signed* old lapse. The intrinsic Jacobi mass book
measures the absolute value; the side of the normal chosen in the very
same actual old solution fixes its sign. Thus no subcriticality on the
whole original DOC, or second observer, needs to be supplied. -/
namespace EMClassification.Tod4
open Set Function Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_the_true_positive_old_graph_lapse_is_its_measured_Jacobi_lapse_and_pays_the_actual_DOC_gap_before_the_deformation
    (D : RestActualOriginalPhysicalEndReceipt H τ) (a1 : D.a=1)
    (u : C30RBase H→ℝ) (e : OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    ContMDiff CutModel RModel ∞ u →
    ∀ n : (q:C30RBase H)→TVec (κ q),
      (∀q,H.g (κ q) (n q) (n q)= -1) →
      (∀q w,H.g (κ q) (n q) (mfderiv CutModel STModel κ q w)=0) →
      (∀q,0< -(H.g (κ q) (H.T (κ q)) (n q))) →
      (∀q,0<K.N q ∧ K.N q<1) →
      (∀q,H.actualOrbitProjection (σ q)=q) ∧
      (∀q,-(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q))=K.N q) ∧
      (∀q,-(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q))∈Ioo (0:ℝ) 1) ∧
      ∀ x∈H.outside,c30rOriginalF H x<1 := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ κ uc n un ort npos jp
  have s (q : C30RBase H) : 0< -(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q)) := by
    simpa only [a1,inv_one,one_smul] using npos q
  have signed (q : C30RBase H) : -(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q))=K.N q := by
    have read := the_measured_old_Jacobi_lapse_is_the_absolute_original_Killing_pairing_of_every_true_unit_normal_on_its_one_section
      D K tag q uc (n q) (un q) (ort q)
    change |K.N q|=|H.g (κ q) (n q) (D.a⁻¹ • H.T (κ q))| at read
    rw [abs_of_pos (jp q).1,actualMetric_symmetry H.g H.lorentz (κ q) (n q) (D.a⁻¹ • H.T (κ q)),
      abs_of_neg (neg_pos.mp (s q))] at read
    exact read.symm
  have sec : ∀q,H.actualOrbitProjection (σ q)=q := fun q=>D.orbit (u q) q
  have la (q : C30RBase H) : -(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q))∈Ioo (0:ℝ) 1 := by
    rw [signed q]
    exact jp q
  have gap := kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC
    H D σ sec n un la
  refine ⟨sec,signed,la,?_⟩
  intro x hx
  have g : -(D.a⁻¹^2*H.g x (H.T x) (H.T x))<1 := sub_pos.mp (gap x hx).1
  simpa only [c30rOriginalF,a1,inv_one,one_pow,one_mul] using g

#print axioms c30rTod5_the_true_positive_old_graph_lapse_is_its_measured_Jacobi_lapse_and_pays_the_actual_DOC_gap_before_the_deformation
end
end EMClassification.Tod4

