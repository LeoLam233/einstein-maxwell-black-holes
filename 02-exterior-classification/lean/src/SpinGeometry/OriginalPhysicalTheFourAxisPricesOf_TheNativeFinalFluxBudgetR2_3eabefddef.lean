import C30RSeatSpin.OriginalPhysicalTheSameTrueScaledAmbientMaxwellKomarAndStationaryRowsPayBothFinalHorizontalFluxFormsAndShiftR4
import TOD2_FORWARD_KN_ACTUAL_EVERY_TRUE_FARADAY_PHASE_HAS_ITS_COMPANION_IN_THE_SPECIFIED_ORIGINAL_HODGE_ORIENTATION_ON_THE_WHOLE_REGULAR_EXTERIOR_AND_EVERY_MARKED_COMPACT_EDGE_CHART_M106
import integration_tod3.RestActualNativeSpacetimeTensorPull

/-! The genuine scaled four-axis component estimates in the original
end writer suffice for the two currents. One native Hodge sign
determines both phased Faraday fields. The same original real corrected
Komar pair is used without a second exterior registration. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse Recovery
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

private theorem native_end_true_slot_bound_for_two_columns (B : ChartBilinear) (L : E→L[ℝ]E)
    (A : ℝ) (A₀ : 0≤A) (slots : ∀i j : Ix4,|B (L (eAxis i)) (L (eAxis j))|≤A) (v w : E) :
    |B (L v) (L w)|≤16*A*‖v‖*‖w‖ := by
  have ex : B (L v) (L w)=∑i:Ix4,∑j:Ix4,v i*(w j*B (L (eAxis i)) (L (eAxis j))) := by
    conv_lhs => rw [←sum_smul_eAxis v,←sum_smul_eAxis w]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have one (i j : Ix4) : |v i*(w j*B (L (eAxis i)) (L (eAxis j)))|≤‖v‖*(‖w‖*A) := by
    rw [abs_mul,abs_mul]
    have vi : |v i|≤‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v i
    have wj : |w j|≤‖w‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) w j
    exact mul_le_mul vi (mul_le_mul wj (slots i j) (abs_nonneg _) (norm_nonneg _))
      (by positivity) (norm_nonneg _)
  have row (i : Ix4) : |∑ j:Ix4,v i*(w j*B (L (eAxis i)) (L (eAxis j)))|≤4*(‖v‖*(‖w‖*A)) := by
    rw [←Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ _ : Ix4,‖v‖*(‖w‖*A) := Finset.sum_le_sum (fun j _=>by rw [Real.norm_eq_abs];exact one i j)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [ex,←Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ _ : Ix4,4*(‖v‖*(‖w‖*A)) := Finset.sum_le_sum (fun i _=>by rw [Real.norm_eq_abs];exact row i)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring

private theorem physical_axis_rotation_extends_to_vectors (X B F : Cov2) (z a b : E) (c d : ℝ)
    (h : ∀i j : Ix4,F z i j=c*X z i j+d*B z i j) :
    chartB F z a b=c*chartB X z a b+d*chartB B z a b := by
  simp only [chartB_eval, h]
  calc
    _ = ∑i:Ix4,∑j:Ix4,(c*(X z i j*(a i*b j))+d*(B z i j*(a i*b j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _=_ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_original_Faraday_and_Hodge_rotate_on_any_pair_of_actual_physical_vectors_in_the_original_communication_domain
    (o : ActualOrientationOn H.outside) (θ : ℝ) (x : H.actualOutsideOpen) (v w : TVec x.val) :
    let X := H.F
    let Y := actualOrientedDual o H.g X
    let F := actualRecoveryUnrotateTensor X Y (Real.cos θ) (-Real.sin θ)
    let J := actualOrientedDual o H.g F
    F x.val v w=Real.cos θ*X x.val v w+(-Real.sin θ)*Y x.val v w ∧
      J x.val v w=Real.sin θ*X x.val v w+Real.cos θ*Y x.val v w := by
  intro X Y F J
  let p := x.val
  let χ := extChartAt STModel p
  let z := χ p
  have src : p∈χ.source := mem_extChartAt_source p
  have tz : z∈χ.target := χ.map_source src
  have place : χ.symm z=x.val := χ.left_inv src
  have hx : χ.symm z∈H.outside := place.symm ▸ x.property
  let L : E→L[ℝ]E := mfderiv STModel STModel χ (χ.symm z)
  have row (K : MetricField M) :
      chartB (coordTensor K p) z (L v) (L w)=K x.val v w := by
    rw [chartB_physical]
    change K (χ.symm z) ((mfderiv STModel STModel χ.symm z) (L v)) ((mfderiv STModel STModel χ.symm z) (L w))=_
    have g := physicalTangent_chart_right_inverse p z tz
    have vv : (mfderiv STModel STModel χ.symm z) (L v)=v := g v
    have ww : (mfderiv STModel STModel χ.symm z) (L w)=w := g w
    rw [vv,ww,place]
  have rot := kn_actual_the_genuine_Faraday_and_Hodge_pair_after_any_constant_charge_phase_is_the_explicit_real_two_by_two_rotation_in_the_specified_original_orientation_not_an_existential_dual H o θ p z tz hx
  have RF := physical_axis_rotation_extends_to_vectors (coordTensor X p) (coordTensor Y p) (coordTensor F p) z
    (L v) (L w) (Real.cos θ) (-Real.sin θ) (fun i j=>(rot.1 i j).trans (by ring))
  have RJ := physical_axis_rotation_extends_to_vectors (coordTensor X p) (coordTensor Y p) (coordTensor J p) z
    (L v) (L w) (Real.sin θ) (Real.cos θ) rot.2
  rw [row F,row X,row Y] at RF
  rw [row J,row X,row Y] at RJ
  exact ⟨RF,RJ⟩

theorem the_actual_scaled_original_four_axis_slots_of_the_genuine_metric_Faraday_Hodge_and_corrected_Komar_pay_the_two_final_flux_rows_and_shift
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (s : SpaceModel→M) (y : SpaceModel)
    (write : E→M) (z : E) (t : E) (V : Ix3→E) (A : ℝ) (A₀ : 0≤A) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let x := s y
    let J : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel write z
    let α := D.a⁻¹
    let H' := knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg : H'.outside=H.outside :=
      kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o := knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let KR := knActualPhysicalCorrectedRealTwo H' o (fun u=>α*D.electric u) (fun u=>α*D.magnetic u)
    let KI := actualCorrectedTwistTwo H' o (fun u=>α*D.electric u) (fun u=>α*D.magnetic u)
    let DF := actualOrientedDual D.orientation H.g H.F
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let φ := Complex.mk (Real.cos phase) (Real.sin phase)*knActualOriginalCoulombPotentialAt H D x
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ phase
    let v : Ix3→E := fun i=>mfderiv NativeSpaceModel STModel s y (endUnitAxis i)
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    MDifferentiableAt NativeSpaceModel STModel s y → (∀ᶠ u in 𝓝 y,∃q,s u=(σ q).val) →
    write z=x → J t=α • H.T x → (∀i,J (V i)=v i) →
    ‖t‖≤A → (∀i,‖V i‖≤A) →
    (∀i j : Ix4, |restMassActualNativeSpacetimeTensorPull write H.g z i j|≤A ∧
      |restMassActualNativeSpacetimeTensorPull write H.F z i j|≤A ∧
      |restMassActualNativeSpacetimeTensorPull write DF z i j|≤A ∧
      |restMassActualNativeSpacetimeTensorPull write KR z i j|≤A ∧
      |restMassActualNativeSpacetimeTensorPull write KI z i j|≤A) →
    ‖U‖≤A → ‖φ‖≤A → (1:ℝ)/4≤U.re →
    (1:ℝ)/2≤1+H.g x (α • H.T x) (α • H.T x) →
    (∀i j, |restMassActualNativeSpatialSectionPull s (fun u=>(pair u).2) y i j|≤nativeEndHorizontalFluxBudget (32*A) ∧
      |restMassActualNativeSpatialSectionPull s (fun u=>(pair u).1) y i j|≤nativeEndHorizontalFluxBudget (32*A)) ∧
    (∀i, |g x (α • H.T x) (v i)|≤nativeEndHorizontalFluxBudget (32*A)) := by
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro x J α H' reg o KR KI DF U φ g pair v sec ss sm phys place tJ vJ tA vA h uA φA gap qgap
  let F := actualRecoveryUnrotateTensor H.F DF (Real.cos phase) (-Real.sin phase)
  let Fd := actualOrientedDual D.orientation H.g F
  obtain ⟨q,hq⟩ := phys.self_of_nhds
  have inside : x∈H.actualOutsideOpen := by
    change s y∈H.actualOutsideOpen
    rw [hq]
    exact (σ q).property
  let xx : H.actualOutsideOpen := ⟨x,inside⟩
  have lift (K : MetricField M) (S : ∀i j : Ix4,|restMassActualNativeSpacetimeTensorPull write K z i j|≤A) (u w : E) :
      |K x (J u) (J w)|≤16*A*‖u‖*‖w‖ := by
    have R (i j : Ix4) : |K x (J (eAxis i)) (J (eAxis j))|≤A := by
      have e := S i j
      change |K (write z) (J (eAxis i)) (J (eAxis j))|≤A at e
      rw [place] at e
      exact e
    exact native_end_true_slot_bound_for_two_columns (K x) J A A₀ R u w
  have L : A≤32*A := by linarith
  have enlarge (K : MetricField M) (S : ∀i j : Ix4,|restMassActualNativeSpacetimeTensorPull write K z i j|≤A) (u w : E) :
      |K x (J u) (J w)|≤32*A*‖u‖*‖w‖ :=
    (lift K S u w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 16*A≤32*A) (norm_nonneg u)) (norm_nonneg w))
  have maxwell (u w : E) :
      |F x (J u) (J w)|≤32*A*‖u‖*‖w‖ ∧ |Fd x (J u) (J w)|≤32*A*‖u‖*‖w‖ := by
    have a := lift H.F (fun i j=>(h i j).2.1) u w
    have b := lift DF (fun i j=>(h i j).2.2.1) u w
    have rc := Real.abs_cos_le_one phase
    have rs := Real.abs_sin_le_one phase
    have rr := the_same_original_Faraday_and_Hodge_rotate_on_any_pair_of_actual_physical_vectors_in_the_original_communication_domain
      D.orientation phase xx (J u) (J w)
    have rf : F x (J u) (J w)=Real.cos phase*H.F x (J u) (J w)+(-Real.sin phase)*DF x (J u) (J w) := rr.1
    have rd : Fd x (J u) (J w)=Real.sin phase*H.F x (J u) (J w)+Real.cos phase*DF x (J u) (J w) := rr.2
    have p {c a' : ℝ} (C : |c|≤1) (B : |a'|≤16*A*‖u‖*‖w‖) : |c*a'|≤16*A*‖u‖*‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul C B (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [rf,rd]
    exact ⟨((abs_add_le _ _).trans (add_le_add (p rc a) (p (by rwa [abs_neg]) b))).trans_eq (by ring),
      ((abs_add_le _ _).trans (add_le_add (p rs a) (p rc b))).trans_eq (by ring)⟩
  exact the_same_scaled_physical_room_and_its_real_final_graph_give_the_two_original_flux_forms_and_shift_with_one_uniform_budget
    D σ phase s y write z t V (32*A) (by positivity) sec ss sm phys place tJ vJ (tA.trans L) (fun i=>(vA i).trans L)
    (enlarge H.g (fun i j=>(h i j).1)) maxwell
    (fun u w=>⟨enlarge KR (fun i j=>(h i j).2.2.2.1) u w,enlarge KI (fun i j=>(h i j).2.2.2.2) u w⟩)
    (uA.trans L) (φA.trans L) gap qgap

#print axioms the_same_original_Faraday_and_Hodge_rotate_on_any_pair_of_actual_physical_vectors_in_the_original_communication_domain
#print axioms the_actual_scaled_original_four_axis_slots_of_the_genuine_metric_Faraday_Hodge_and_corrected_Komar_pay_the_two_final_flux_rows_and_shift

end
end EMClassification.Tod3.C30RSeatFlux
