import TOD4_TOD5_S1_ACTUAL_SMOOTH_TEMPORAL_HALF_MARGIN_PRODUCES_A_TRUE_POSITIVE_UNIT_VERTICAL_FIELD_R2
import TOD4_S1_ACTUAL_TIMELIKE_AUXILIARY_VERTICAL_CLOCK_R4

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual same temporal function and its strict half-margin
produce a short smooth physical vertical flow. The time parameter
itself increases that same scalar by precisely t for every nearby
physical launch, including negative times. No separate flow or
independent vertical clock is assumed. -/
theorem actualS1_original_temporal_half_margin_produces_short_true_vertical_flow_with_its_exact_clock
    (g a : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (q : SpaceTimeModel) (qU : q∈U)
    (τ : SpaceTimeModel→ℝ) (τS : ContDiffOn ℝ ∞ τ U)
    (W : SpaceTimeModel→SpaceTimeModel) (WS : ContDiffOn ℝ ∞ W U)
    (T : ∀ z∈U,chartB g z (W z) (W z)<0)
    (pos : ∀ z∈U,∀ w≠(0:SpaceTimeModel),0<chartB a z w w)
    (margin : ∀ z∈U,∀ u : SpaceTimeModel,
      chartB a z u u=1→chartB g z u u≤0→chartB g z u (W z)≤0→
      (1/2:ℝ)≤fderiv ℝ τ z u) :
    let Z := fun z=>(fderiv ℝ τ z (W z))⁻¹ • W z
    ∃ (V : Set SpaceTimeModel) (r : ℝ) (Φ : SpaceTimeModel×ℝ→SpaceTimeModel),
      IsOpen V∧q∈V∧0<r∧V⊆U∧
      ContDiffOn ℝ ∞ Φ (V×ˢIoo (-r) r)∧
      (∀ x∈V,Φ (x,0)=x) ∧
      ∀ x∈V,∀ t∈Icc (-r) r,
        Φ (x,t)∈U ∧ HasDerivAt (fun s=>Φ (x,s)) (Z (Φ (x,t))) t ∧
        τ (Φ (x,t))=τ x+t ∧
        chartB g (Φ (x,t)) (Z (Φ (x,t))) (Z (Φ (x,t)))<0 ∧
        chartB g (Φ (x,t)) (Z (Φ (x,t))) (W (Φ (x,t)))<0 := by
  intro Z
  obtain ⟨ZS,ZN⟩ := actualS1_same_temporal_half_margin_produces_original_future_unit_vertical_field
    g a U Uo τ τS W WS T pos margin
  obtain ⟨B,Bo,qB,Φ,ΦS,zero,arc⟩ := actualS1_native_temporal_observer_true_smooth_short_flow Z q U Uo qU ZS
  obtain ⟨A,hA,C,hC,AC⟩ := mem_nhds_prod_iff.mp (Bo.mem_nhds qB)
  obtain ⟨V,VA,Vo,qV⟩ := _root_.mem_nhds_iff.mp (inter_mem hA (Uo.mem_nhds qU))
  obtain ⟨r,r0,rC⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hC
  have incl (x : SpaceTimeModel) (X : x∈V) (t : ℝ) (Y : t∈Icc (-r) r) : (x,t)∈B := by
    have YC : t∈closedBall (0:ℝ) r := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      exact Y
    exact AC ⟨(VA X).1,rC YC⟩
  refine ⟨V,r,Φ,Vo,qV,r0,fun x X=>(VA X).2,
    ΦS.mono (fun w W=>incl w.1 W.1 w.2 (Ioo_subset_Icc_self W.2)),?_,?_⟩
  · intro x X
    exact zero x (incl x X 0 ⟨neg_nonpos.mpr r0.le,r0.le⟩)
  · intro x X t T
    let γ : ℝ→SpaceTimeModel := fun u=>Φ (x,u)
    have last := arc (x,t) (incl x X t T)
    have lastZ := ZN _ last.1
    refine ⟨last.1,last.2,?_,lastZ.2.1,lastZ.2.2⟩
    let l := min 0 t
    let u := max 0 t
    have i : Icc l u⊆Icc (-r) r := Icc_subset_Icc
      (le_min (neg_nonpos.mpr r0.le) T.1) (max_le r0.le T.2)
    have j : l≤u := (min_le_left _ _).trans (le_max_left _ _)
    have G0 : γ 0=x := zero x (incl x X 0 ⟨neg_nonpos.mpr r0.le,r0.le⟩)
    have A : ContinuousOn (τ∘γ) (Icc l u) :=
      τS.continuousOn.comp
        (ΦS.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y Y=>incl x X y (i Y)))
        (fun y Y=>(arc (x,y) (incl x X y (i Y))).1)
    have D (y : ℝ) (Y : y∈Ioo l u) := arc (x,y) (incl x X y (i (Ioo_subset_Icc_self Y)))
    have Eq := actualS1_clock_runs_by_the_same_actual_flow_parameter τ γ Z l u j A
      (fun y Y=>(D y Y).2) (fun y Y=>⟨fderiv ℝ τ (γ y),
        ((τS.contDiffAt (Uo.mem_nhds (D y Y).1)).differentiableAt (by simp)).hasFDerivAt,
        (ZN _ (D y Y).1).1⟩)
    change τ (γ t)=τ x+t
    rcases le_total 0 t with h|h
    · rw [show l=0 from min_eq_left h,show u=t from max_eq_right h,G0,sub_zero] at Eq
      linarith only [Eq]
    · rw [show l=t from min_eq_right h,show u=0 from max_eq_left h,G0,zero_sub] at Eq
      linarith only [Eq]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_temporal_half_margin_produces_short_true_vertical_flow_with_its_exact_clock
