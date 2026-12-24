import C30RSeatSpin.ActualStaticOrdinaryReferencePhysicalSmoothScreenPacket
import C30RSeatSpin.TwoPhysicalMaterialReferencesOfOneMarkHaveTheSameTrueEndR2
import TOD2_C30R_ACTUAL_THE_SAME_GENUINE_POSITIVE_OLD_GAUSSIAN_REFERENCE_OWNS_ITS_STATIC_DEVELOPED_CENTER_WITHOUT_NEW_FIELDS_OR_ANGULAR_TRANSITIONS_M460

/-! The true section count and the static analytic development may use
different material times or transverse radii at an ordinary finite mark.
The source closure and the compact separating physical radius show that
their true inward tails are cofinal. The developed point and the positive
physical lapse limit are therefore properties of the very end counted
in the original quotient, not of an auxiliary end. -/
namespace EMClassification.Tod3.Recovery.C30RSeatSpin
open Set Filter Function Metric Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open EMClassification.C30RSeatEnds ClassificationInput Topology
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_every_counted_original_ordinary_end_has_its_real_static_development_limit_and_vanishing_lapse_without_a_second_collar_hypothesis
    {H : ClassificationInput (M:=M) (S:=S)} {R : OriginalC30RSignedDegreeSection H}
    {c : edgeComponents R.sectionSet} (counted : PhysicalReferenceForOneOriginalMark R c)
    (up : Bool) (ord : ∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
    (I : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val)) (b₀ : ℝ)
    (Iread : ∀s>b₀,∀y : ↥c.val,∃r : ↥(Ioo (0:ℝ) counted.a),
      r.val=Real.exp (-s) ∧ I.symm (s,y)=counted.b (r,y))
    {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (A : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u : OrbitSpace H.flow H.outside→ℝ)
    (F : MetricField M) (fields : ∀q,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u F q)
    (Y : OrbitSpace H.flow H.outside→SpaceModel)
    (reg : ∀q y,y∈(A.chart q).target→ContDiffAt ℝ ∞ (Y∘(A.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(A.chart q).symm) y).transpose*
        actualNativeSpatialJacobian (Y∘(A.chart q).symm) y=
          Real.exp (u ((A.chart q).symm y))^2 • A.metric q y) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q) →
    (∃p : SpaceModel,∀U : Set SpaceModel,U∈𝓝 p→∃T : ℝ,
      ∀s≥T,∀y : ↥c.val,Y (I.symm (s,y))∈U) ∧
    (∀a>0,∃T : ℝ,∀s≥T,∀y : ↥c.val,Real.exp (u (I.symm (s,y)))<a) := by
  classical
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro ss ac
  obtain ⟨P,ch,u₀,V,N,ε,ep,_,man,_,vs,_,_,gm,gp,⟨δ,dp,smooth⟩,zero,enter,_,face,matched⟩ :=
    kn_actual_the_ordinary_physical_reference_used_by_the_real_section_owns_its_own_positive_screen_and_smooth_signed_exponential H R c up ord
  let C := ↥c.val
  letI : ChartedSpace (ℝ×ℝ) C := ch
  let K := RModel.prod (𝓘(ℝ,ℝ×ℝ))
  letI : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C := man
  let Q := if up then H else H.horizonTimeReverse
  let J := fun z : ℝ×(ℝ×C) => Q.actualExpBase (V z.2,z.1 • N z.2)
  letI : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,hl⟩ := c.property
  let y₀ : C := ⟨l,hl ▸ mem_connectedComponent⟩
  have compact : IsCompact c.val := by
    rw [←hl]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI : CompactSpace C := isCompact_iff_compactSpace.mp compact
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp (hl ▸ isConnected_connectedComponent.isPreconnected)
  let d := min ε δ
  have dpos : 0<d := lt_min ep dp
  have js (r : ℝ) (hr : r∈Ioo (-d) d) (y : C) :
      ContMDiffAt (RModel.prod K) STModel ∞ J (r,(0,y)) :=
    smooth r ⟨(neg_le_neg (min_le_right ε δ)).trans_lt hr.1,hr.2.trans_le (min_le_right ε δ)⟩ y
  have enters (r : ℝ) (hr : r∈Ioo 0 d) (w : ℝ×C) : J (r,w)∈H.outside :=
    enter r ⟨hr.1,hr.2.trans_le (min_le_left ε δ)⟩ w
  obtain ⟨p,T,_,B,_,L,_,rate,lim⟩ :=
    kn_actual_the_one_true_original_ordinary_reference_gives_its_static_developing_point_and_its_physical_lapse_limit_on_all_angles_of_the_same_old_end
      H D σ A u F fields Y reg V J y₀ d dpos (H.actualOrdinarySectionForm (fun y : C=>y.val.val.point))
      gp zero (fun w=>(face w).1) enters ss ac vs js (fun w=>(face w).2) gm
  have transport (a : ℝ) : ∃b : ℝ,∀s≥b,∀y : C,∃t≥a,∃w : C,
      ∃h : J (Real.exp (-t),(0,w))∈H.outside,
        I.symm (s,y)=H.actualOrbitProjection ⟨J (Real.exp (-t),(0,w)),h⟩ := by
    obtain ⟨v,vp,hasInclusion⟩ :=
      (two_actual_zero_time_references_with_the_same_separated_original_mark_have_identical_deep_end_filters_before_any_global_count counted P).1
        (Real.exp (-a)) (Real.exp_pos _)
    refine ⟨max (b₀+1) (-Real.log v+1),?_⟩
    intro s hs y
    have bl : b₀<s := (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_left _ _).trans hs)
    have vl : -Real.log v<s := (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hs)
    obtain ⟨r,rr,re⟩ := Iread s bl y
    have rv : r.val<v := by
      rw [rr]
      exact (Real.lt_log_iff_exp_lt vp).mp (by linarith)
    have e : counted.b (r,y)∈P.b '' {z | z.1.val<Real.exp (-a)} :=
      hasInclusion ⟨(r,y),rv,rfl⟩
    obtain ⟨⟨r',w⟩,small,re'⟩ := e
    have rr' : r'.val<Real.exp (-a) := small
    let t := -Real.log r'.val
    have ta : a≤t := by
      have h := (Real.log_lt_iff_lt_exp r'.property.1).mpr rr'
      dsimp only [t]
      linarith
    have ex : Real.exp (-t)=r'.val := by dsimp only [t]; rw [neg_neg,Real.exp_log r'.property.1]
    obtain ⟨mem,same⟩ := matched (r',w)
    have inside : J (Real.exp (-t),(0,w))∈H.outside := by
      rw [ex]
      exact mem
    refine ⟨t,ta,w,inside,re.trans (re'.symm.trans (same.trans ?_))⟩
    exact congrArg H.actualOrbitProjection (Subtype.ext (congrArg (fun r : ℝ=>J (r,(0,w))) ex.symm))
  constructor
  · refine ⟨p,?_⟩
    intro U Up
    obtain ⟨a,_,hu⟩ := lim U Up
    obtain ⟨b,deep⟩ := transport a
    refine ⟨b,?_⟩
    intro s hs y
    obtain ⟨t,ht,w,h,eq⟩ := deep s hs y
    let q : H.actualOutsideOpen := ⟨J (Real.exp (-t),(0,w)),h⟩
    have real :
        actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection) q.val =
          Y (H.actualOrbitProjection q) :=
      actual_recovery_extended_DOC_read_on_its_physical_source H _ _ q
    have inU := hu t ht w
    change actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection) q.val∈U at inU
    rw [real] at inU
    rw [eq]
    exact inU
  · intro a ap
    have mul : Tendsto (fun s : ℝ=>(1/2:ℝ)*s) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have endLimit : Tendsto (fun s : ℝ=>L*Real.exp (-(1/2:ℝ)*s)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,neg_mul,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp mul).const_mul L
    obtain ⟨a₀,small⟩ := eventually_atTop.mp (endLimit.eventually (Iio_mem_nhds ap))
    obtain ⟨b,deep⟩ := transport (max T a₀)
    refine ⟨b,?_⟩
    intro s hs y
    obtain ⟨t,ht,w,h,eq⟩ := deep s hs y
    let q : H.actualOutsideOpen := ⟨J (Real.exp (-t),(0,w)),h⟩
    have real : actualRecoveryOriginalOrbitLapse H u q.val=Real.exp (u (H.actualOrbitProjection q)) :=
      actual_recovery_extended_DOC_read_on_its_physical_source H _ _ q
    have price := (rate t ((le_max_left _ _).trans ht) w).2.2
    change actualRecoveryOriginalOrbitLapse H u q.val≤_ at price
    rw [real] at price
    rw [eq]
    exact price.trans_lt (small t ((le_max_right _ _).trans ht))
end
end EMClassification.Tod3.Recovery.C30RSeatSpin

#print axioms EMClassification.Tod3.Recovery.C30RSeatSpin.kn_actual_every_counted_original_ordinary_end_has_its_real_static_development_limit_and_vanishing_lapse_without_a_second_collar_hypothesis
