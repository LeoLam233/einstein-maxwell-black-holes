import C30RSeatSpin.OriginalPhysicalTheSameActualFixedAlphaGraphPaysItsIntrinsicScalarFromItsClockFreeWrittenMetricAndThirdHeightJetsR2
import C30RSeatEndsEveryMeasuredInnerAnnulusSuppliesOneJointlyBoundedFullRankOneFieldBookWithAllNativeJetPricesUniformInTheTrueDeformationParameterR3
import C30RSeatEndsTheActualCompactPhysicalRangeOfTheFullErnstDeformationGivesAllAnnularJetErrorsWithoutRequiringItsNonlinearPositiveDenominatorDomainToBeConvexR2
import C30RSeatEndsTheExactExtremeSharpMetricAtEveryActualAngularMarkHasTheNativeRankOneScreenAndPositiveCommonDilatonOfItsLiteralLimitingErnstTripleR4

/-! The actual three gauged Ernst fields and the original metric and
stationary vector constitute one finite physical book. The clock-free
ambient form needed on the final slice is read from that same book,
without the additional sharp conformal factor, and with the physical
ADM normalization included before reading any component. The compact
nonsingular range argument therefore transports all original native
word errors to precisely those metric components. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic Recovery StationaryRicci ChartCovariance C30RSeatEnds WedgeEdge
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)

def actualOriginalClockFreeBookGap (a : ℝ) (p : Book) : ℝ :=
  1-a^2*originalSharpSpacetimeBookStationaryNorm p

def actualOriginalClockFreeBookMetricSlot (a : ℝ) (i j : Ix4) (p : Book) : ℝ :=
  let f := a^2*originalSharpSpacetimeBookStationaryNorm p
  let b := p (some (.inr (.inr 0)))
  let e := p (some (.inr (.inr 1)))
  let w := p (some (.inr (.inr 2)))
  let d := ((1-f+(a*b)^2+(a*e)^2)/2)^2+(a^2*w/2)^2
  let c := p (some (.inl (i,j)))
  let u := a*originalSharpSpacetimeBookStationaryRow p i
  let v := a*originalSharpSpacetimeBookStationaryRow p j
  d*(c-(2-f)/(actualOriginalClockFreeBookGap a p)^2*u*v)

private theorem actual_original_clock_free_book_gap_smooth (a : ℝ) :
    ContDiff ℝ ∞ (actualOriginalClockFreeBookGap a) := by
  unfold actualOriginalClockFreeBookGap
  exact contDiff_const.sub (contDiff_const.mul
    (the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).1)

private theorem actual_original_clock_free_book_slots_smooth (a : ℝ) (i j : Ix4) :
    ContDiffOn ℝ ∞ (actualOriginalClockFreeBookMetricSlot a i j) {p | 0<actualOriginalClockFreeBookGap a p} := by
  let A : Set Book := {p | 0<actualOriginalClockFreeBookGap a p}
  have sc : ContDiff ℝ ∞ (fun p : Book=>a^2*originalSharpSpacetimeBookStationaryNorm p) :=
    contDiff_const.mul
      (the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots i j).1
  have sr (k : Ix4) : ContDiff ℝ ∞ (fun p : Book=>a*originalSharpSpacetimeBookStationaryRow p k) := by
    unfold originalSharpSpacetimeBookStationaryRow
    fun_prop
  have ds : ContDiff ℝ ∞ (fun p : Book=>
      ((1-a^2*originalSharpSpacetimeBookStationaryNorm p+
        (a*p (some (.inr (.inr 0))))^2+(a*p (some (.inr (.inr 1))))^2)/2)^2+
        (a^2*p (some (.inr (.inr 2)))/2)^2) := by
    change ContDiff ℝ ∞ (fun p : Book=>
      ((1-(fun q : Book=>a^2*originalSharpSpacetimeBookStationaryNorm q) p+
        (a*p (some (.inr (.inr 0))))^2+(a*p (some (.inr (.inr 1))))^2)/2)^2+
        (a^2*p (some (.inr (.inr 2)))/2)^2)
    fun_prop (disch:=assumption)
  have gs := (actual_original_clock_free_book_gap_smooth a).pow 2
  have c : ContDiffOn ℝ ∞ (fun p : Book=>(2-a^2*originalSharpSpacetimeBookStationaryNorm p)/
      (actualOriginalClockFreeBookGap a p)^2) A :=
    ((contDiff_const.sub sc).contDiffOn).div gs.contDiffOn
      (fun p hp=>(pow_pos (show 0<actualOriginalClockFreeBookGap a p from hp) _).ne')
  have slot : ContDiff ℝ ∞ (fun p : Book=>p (some (.inl (i,j)))) := contDiff_apply ℝ ℝ _
  exact ds.contDiffOn.mul (slot.contDiffOn.sub ((c.mul (sr i).contDiffOn).mul (sr j).contDiffOn))

theorem every_native_jet_of_the_same_clock_free_ADM_rank_metric_has_the_original_linear_error_on_the_true_positive_gap_end_room
    {I : Type*} (a : ℝ) (K : Set X) (scale : I→ℝ) (scale₂ : ∀n,0≤scale n)
    (O : I→Set X) (Oo : ∀n,IsOpen (O n)) (sub : ∀n,K⊆O n)
    (f h : I→X→Book) (fs : ∀n,ContDiffOn ℝ ∞ (f n) (O n)) (hs : ∀n,ContDiffOn ℝ ∞ (h n) (O n))
    (ctrl : OriginalSharpAnnularJetControl K scale f h)
    (gap : ∀n,∀z∈K,1/2≤actualOriginalClockFreeBookGap a (f n z) ∧
      1/2≤actualOriginalClockFreeBookGap a (h n z)) :
    (∀n,∃ W : Set X,IsOpen W ∧ K⊆W ∧ W⊆O n ∧
      ∀i j,ContDiffOn ℝ ∞ (actualOriginalClockFreeBookMetricSlot a i j ∘ f n) W ∧
        ContDiffOn ℝ ∞ (actualOriginalClockFreeBookMetricSlot a i j ∘ h n) W) ∧
    ∀i j,∀l : List Ix4,∃ C≥0,∀n,∀z∈K,
      |gncActualOrdinaryWord l (actualOriginalClockFreeBookMetricSlot a i j ∘ f n) z-
        gncActualOrdinaryWord l (actualOriginalClockFreeBookMetricSlot a i j ∘ h n) z|≤C*scale n := by
  classical
  let U : Set Book := {p | 0<actualOriginalClockFreeBookGap a p}
  have Uo : IsOpen U :=
    isOpen_lt continuous_const (actual_original_clock_free_book_gap_smooth a).continuous
  constructor
  · intro n
    let W := (O n)∩(f n) ⁻¹' U∩(h n) ⁻¹' U
    have Wa : IsOpen ((O n)∩(f n) ⁻¹' U) :=
      (fs n).continuousOn.isOpen_inter_preimage (Oo n) Uo
    have Wo : IsOpen W :=
      ((hs n).continuousOn.mono inter_subset_left).isOpen_inter_preimage Wa Uo
    refine ⟨W,Wo,fun z hz=>⟨⟨sub n hz,lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gap n z hz).1⟩,
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gap n z hz).2⟩,fun _ hz=>hz.1.1,?_⟩
    intro i j
    exact ⟨(actual_original_clock_free_book_slots_smooth a i j).comp ((fs n).mono fun _ hz=>hz.1.1)
        (fun _ hz=>hz.1.2),
      (actual_original_clock_free_book_slots_smooth a i j).comp ((hs n).mono fun _ hz=>hz.1.1)
        (fun _ hz=>hz.2)⟩
  · obtain ⟨B,bp,_,_,bound⟩ := ctrl []
    let box := Metric.closedBall (0:Book) B ∩ {p | 1/2≤actualOriginalClockFreeBookGap a p}
    have boxc : IsCompact box := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (actual_original_clock_free_book_gap_smooth a).continuous)
    have safe : box⊆U := fun _ hq=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hq.2
    have xf (n : I) : MapsTo (f n) K box := by
      intro z hz
      exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet]
        using (bound n z hz).1,(gap n z hz).1⟩
    have xh (n : I) : MapsTo (h n) K box := by
      intro z hz
      exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet]
        using (bound n z hz).2.1,(gap n z hz).2⟩
    intro i j
    exact the_native_four_dimensional_end_jets_of_a_parameterized_deformation_only_need_its_compact_actual_value_range_inside_the_true_nonsingular_room
      K scale scale₂ O Oo sub U box Uo boxc safe (actualOriginalClockFreeBookMetricSlot a i j)
      (actual_original_clock_free_book_slots_smooth a i j) f h fs hs xf xh ctrl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem the_clock_free_ADM_book_slot_is_the_same_written_original_metric_and_no_extra_sharp_conformal_factor
    (D : RestActualOriginalPhysicalEndReceipt H τ) (write : X→M) (t : X→X) (z : X)
    (v : mfderiv NativeSpaceTimeModel STModel write z (t z)=H.T (write z)) :
    let G := restMassActualNativeSpacetimeTensorPull write H.g
    let α := D.a⁻¹
    let U := fun w=>(1-knActualRawPhysicalMarkedErnst H D (write w))/2
    let p := originalSharpSpacetimeReadingBook 0 (G z) (t z)
      (D.electric (write z)) (D.magnetic (write z)) (D.twist (write z))
    actualOriginalClockFreeBookGap α p=1+H.g (write z) (α • H.T (write z)) (α • H.T (write z)) ∧
    ∀i j,actualOriginalEndClockFreeWrittenAmbient G (fun w=>α • t w) U z i j=
      actualOriginalClockFreeBookMetricSlot α i j p := by
  intro G α U p
  let b := chartB G z
  let m := write z
  have old : b (t z) (t z)=H.g m (H.T m) (H.T m) := by
    let J : X→L[ℝ]X := mfderiv NativeSpaceTimeModel STModel write z
    have exactT : J (t z)=H.T m := v
    have written := the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns
      write H.g z (t z) (t z)
    change b (t z) (t z)=H.g m (J (t z)) (J (t z)) at written
    exact written.trans (congrArg (fun k : X=>H.g m k k) exactT)
  have norm : originalSharpSpacetimeBookStationaryNorm p= -b (t z) (t z) :=
    the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity
      0 G z (t z) _ _ _
  have normalized : α^2*originalSharpSpacetimeBookStationaryNorm p= -b (α • t z) (α • t z) := by
    rw [norm]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  have scaled : b (α • t z) (α • t z)=H.g m (α • H.T m) (α • H.T m) := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,old]
  have row (i : Ix4) : originalSharpSpacetimeBookStationaryRow p i=b (t z) (eAxis i) := by
    change _=chartB G z (t z) (eAxis i)
    rw [chartB_eval]
    unfold originalSharpSpacetimeBookStationaryRow
    simp only [p,originalSharpSpacetimeReadingBook]
    apply Finset.sum_congr rfl
    intro j _
    simp [eAxis,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm,mul_comm]
  have entry (i j : Ix4) : b (eAxis i) (eAxis j)=G z i j := by
    change chartB G z (eAxis i) (eAxis j)=_
    rw [chartB_eval]
    simp [eAxis,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
  have complex : Complex.normSq (U z)=
      ((1-α^2*originalSharpSpacetimeBookStationaryNorm p+(α*D.electric m)^2+(α*D.magnetic m)^2)/2)^2+
        (α^2*D.twist m/2)^2 := by
    let c : ℝ := -(α^2*H.g m (H.T m) (H.T m))-(α*D.electric m)^2-(α*D.magnetic m)^2
    let d : ℝ := α^2*D.twist m
    have Uwrite : U z=Complex.mk ((1-c)/2) (-d/2) := by
      change (1-((c:ℂ)+Complex.I*(d:ℂ)))/2=_
      apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im] <;> ring
    rw [Uwrite,norm,old,Complex.normSq_apply]
    dsimp only [c,d]
    ring
  refine ⟨?_,?_⟩
  · rw [actualOriginalClockFreeBookGap,normalized,scaled]
    ring
  · intro i j
    change nativeOriginalEndCylinderRankForm b (α • t z) (Complex.normSq (U z)) (eAxis i) (eAxis j)=_
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,complex]
    unfold actualOriginalClockFreeBookMetricSlot actualOriginalClockFreeBookGap
    have gg : p (some (.inl (i,j)))=G z i j := rfl
    have er : p (some (.inr (.inr 0)))=D.electric m := rfl
    have mr : p (some (.inr (.inr 1)))=D.magnetic m := rfl
    have tr : p (some (.inr (.inr 2)))=D.twist m := rfl
    rw [gg,er,mr,tr,normalized,entry i j,row i,row j]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring

#print axioms the_clock_free_ADM_book_slot_is_the_same_written_original_metric_and_no_extra_sharp_conformal_factor
#print axioms every_native_jet_of_the_same_clock_free_ADM_rank_metric_has_the_original_linear_error_on_the_true_positive_gap_end_room
end
end EMClassification.Tod3.C30RSeatFlux
