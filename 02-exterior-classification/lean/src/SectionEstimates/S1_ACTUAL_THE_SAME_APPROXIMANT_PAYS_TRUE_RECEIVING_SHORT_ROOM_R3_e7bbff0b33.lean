import TOD4_TOD5_S1_ACTUAL_ONLY_GENUINELY_ACTIVE_NATIVE_OVERLAPS_PAY_A_COMPACT_INVERSE_CONE_COMPARISON_PRICE_R5
import TOD4_TOD5_S1_ACTUAL_TWO_REAL_WEAK_ROOMS_AT_ANY_COMMON_CLOCK_OVERLAP_GIVE_THE_SAME_PHYSICAL_METRIC_SWITCH_R7
import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTHED_CONORMAL_MARGIN_TRANSFERS_TO_EVERY_REAL_RECEIVING_CHART_WITH_ITS_OWN_INVERSE_NORM_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6800000 in
/-- Every active smoother is transferred at its own height
between the two true written short rooms. On the genuine
closed receiving support the inverse price is uniform. This uniform price is paid before choosing any of the smooth
approximants: the finite blend can choose its common numerical
accuracy after fixing the margin, without a circular dependence. -/
theorem actualS1_the_active_receiving_overlap_pays_one_margin_before_any_original_smoothing_approximation_is_chosen
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (V : (x : M)→TVec x)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (E P T : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A)))
    (e f : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W B : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E)
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (R : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D f B)
    (χ : Quotient (actualS1ShortLocalFlowSetoid U φ r A)→ℝ)
    (K : Set SpaceModel) (KC : IsCompact K) (KT : K⊆e.target)
    (supp : tsupport χ⊆f.source)
    (aD : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source)
    (bD : ContDiffOn ℝ ∞ (e.symm.trans f).symm (e.symm.trans f).target)
    (m : ℝ) (m₀ : 0<m) :
    let Q := K∩tsupport (χ∘e.symm)
    let a := e.symm.trans f
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    let k := actualS1NativeProductMetric (coordTensor H.g R.m) R.F
    ∃ η>0,∀ (h u : SpaceModel→ℝ),
    (∀ x∈Q,e.symm x∈W.O∩B.O∧h (a x)∈W.J∩B.J) →
    (∀ x∈Q,u=ᶠ[𝓝 x]h∘a) →
    (∀ x∈Q,DifferentiableAt ℝ h (a x)∧
      ∀ v : ℝ×SpaceModel,‖v‖=1→k (h (a x),a x) v v≤0→k (h (a x),a x) v (1,0)≤0→
        m≤v.1-fderiv ℝ h (a x) v.2) →
    ∀ x∈Q,∀ v : ℝ×SpaceModel,
      g (u x,x) v v≤0→g (u x,x) v (1,0)<0→η*‖v‖≤v.1-fderiv ℝ u x v.2 := by
  intro Q a g k
  obtain ⟨L,L₀,control⟩ :=
    actualS1_a_genuine_active_closed_weight_support_pays_one_inverse_price_in_its_receiving_native_chart
      e f χ K KC KT supp aD bD
  refine ⟨m/L,div_pos m₀ L₀,?_⟩
  intro h u domains trace price x X v vc vf
  obtain ⟨xA,ij,iL⟩ := control x X.1 X.2
  let J := actualS1FixedClockLinearSwitch (fderiv ℝ a x)
  let I := actualS1FixedClockLinearSwitch (fderiv ℝ a.symm (a x))
  have aD' : DifferentiableAt ℝ a x := (aD.contDiffAt (a.open_source.mem_nhds xA)).differentiableAt (by simp)
  have hx : u x=h (a x) := (trace x X).eq_of_nhds
  let y := e.symm x
  have yy : e y=x := e.right_inv (KT X.1)
  have ay : f y=a x := rfl
  obtain ⟨Y,Tt⟩ := domains x X
  have bridge :=
    actualS1_two_original_written_weak_height_rooms_share_their_true_physical_metric_on_every_fixed_clock_overlap
      H π V U φ r A τ clk E P T D e f W B N R aD y Y (h (a x)) Tt
  change (actualS1FixedClockLinearSwitch (fderiv ℝ a (e y))) (1,0)=(1,0) ∧
    ∀ u : ℝ×SpaceModel,(actualS1FixedClockLinearSwitch (fderiv ℝ a (e y)) u).1=u.1∧
      ∀ w : ℝ×SpaceModel,g (h (a x),e y) u w=
        k (h (a x),f y)
          (actualS1FixedClockLinearSwitch (fderiv ℝ a (e y)) u)
          (actualS1FixedClockLinearSwitch (fderiv ℝ a (e y)) w) at bridge
  rw [yy,ay,←hx] at bridge
  have tk : (u x,a x)=(h (a x),a x) := Prod.ext hx rfl
  have U' : k (h (a x),a x) (J v) (J v)≤0 := by
    rw [←tk,←(bridge.2 v).2 v]
    exact vc
  have F' : k (h (a x),a x) (J v) (1,0)<0 := by
    rw [←tk,←bridge.1,←(bridge.2 v).2 (1,0)]
    exact vf
  have D' := actualS1_true_moved_conormal_margin_homogenizes_to_every_original_future_direction
    (k (h (a x),a x)) (fderiv ℝ h (a x)) m (price x X).2 (J v) U' F'
  have same : (J v).1-fderiv ℝ h (a x) (J v).2=v.1-fderiv ℝ u x v.2 :=
    (actualS1_same_height_under_the_actual_fixed_clock_transverse_switch_has_the_same_conormal_on_the_written_moved_vector
      a u h x v.2 v.1 aD' (price x X).1 (trace x X)).symm
  have j : I (J v)=v := congrArg (fun F : ActualS1NativeProductModel→L[ℝ]ActualS1NativeProductModel=>F v) ij
  have bound : ‖v‖≤L*‖J v‖ := by
    calc
      ‖v‖=‖I (J v)‖ := congrArg (fun w : ActualS1NativeProductModel=>‖w‖) j.symm
      _≤‖I‖*‖J v‖ := I.le_opNorm _
      _≤L*‖J v‖ := mul_le_mul_of_nonneg_right iL (norm_nonneg (J v))
  rw [same] at D'
  calc
    _≤(m/L)*(L*‖J v‖) := mul_le_mul_of_nonneg_left bound (div_nonneg m₀.le L₀.le)
    _=m*‖J v‖ := by rw [←mul_assoc,div_mul_cancel₀ m L₀.ne']
    _≤_ := D'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_active_receiving_overlap_pays_one_margin_before_any_original_smoothing_approximation_is_chosen
