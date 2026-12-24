import TOD4_S1_ACTUAL_ORIGINAL_NORMAL_ROOM_WITH_SAME_LOCAL_OBSERVER_R2
import TOD4_S1_ACTUAL_COMPACT_WIDENED_AUXILIARY_UNIT_CHART_SPEED_R2
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 950000 in
/-- Any one original smooth observation has one true derivative bound
on original compact auxiliary-unit velocities (including wider-cone
ones). The finite cover and derivative bound depend on neither the
curve nor its duration. -/
theorem ClassificationInput.actualS1_original_compact_auxiliary_unit_velocities_bound_same_smooth_observation
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (Kc : IsCompact K) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    (F : M→Y) (FS : ∀ p,ContDiffOn ℝ ∞ (F∘(extChartAt STModel p).symm) (extChartAt STModel p).target) :
    ∃ C>0,∀ (γ : ℝ→M) (t : ℝ),γ t∈K→ContinuousAt γ t→
      (∀ p,γ t∈(extChartAt STModel p).source→
        let b := (extChartAt STModel p)∘γ
        ∃ u,HasDerivAt b u t ∧ H.originalAuxiliaryNullMetric V p (b t) u u=1) →
      ∃ w,HasDerivAt (F∘γ) w t ∧ ‖w‖≤C := by
  classical
  have localPrice (p : K) :
      ∃ U : Set M,IsOpen U ∧ p.val∈U ∧ U⊆(extChartAt STModel p.val).source ∧
        ∃ C : ℝ,0≤C ∧ ∀ y∈U,∀ u : SpaceTimeModel,
          H.originalAuxiliaryNullMetric V p.val (extChartAt STModel p.val y) u u=1→
          ‖fderiv ℝ (F∘(extChartAt STModel p.val).symm) (extChartAt STModel p.val y) u‖≤C := by
    let e := extChartAt STModel p.val
    let z := e p.val
    obtain ⟨O,Oo,Z,sub,_A,_C,_CV,AC,pos⟩ :=
      H.actualS1_original_event_has_normal_room_for_same_local_observer V p.val VS (KT p p.property)
    obtain ⟨r,r0,R⟩ := Metric.mem_nhds_iff.mp (Oo.mem_nhds Z)
    let W := closedBall z (r/2)
    have WO : W⊆O := (closedBall_subset_ball (half_lt_self r0)).trans R
    let U := e.source ∩ e⁻¹'ball z (r/2)
    have Uo : IsOpen U := (continuousOn_extChartAt p.val).isOpen_inter_preimage
      (isOpen_extChartAt_source p.val) isOpen_ball
    have up : p.val∈U := ⟨mem_extChartAt_source p.val,mem_ball_self (half_pos r0)⟩
    have WC : IsCompact W := isCompact_closedBall _ _
    obtain ⟨m,m0,_,_,P⟩ := Tod4.actualS1_auxiliary_positive_chart_compact_two_sided_speed
      (H.originalAuxiliaryNullMetric V p.val) W WC (AC.mono WO) (fun x X=>pos x (WO X))
    let f := F∘e.symm
    have f1 : ContinuousOn (fderiv ℝ f) W := by
      have a := (FS p.val).fderiv_of_isOpen (isOpen_extChartAt_target p.val) (m:=0) (by simp)
      exact a.continuousOn.mono (WO.trans sub)
    obtain ⟨D,DD⟩ := WC.exists_bound_of_continuousOn f1
    let A := max D 0
    have A0 : 0≤A := le_max_right _ _
    refine ⟨U,Uo,up,inter_subset_left,A*(Real.sqrt m)⁻¹,by positivity,fun y Y u Hunit=>?_⟩
    have ZW : e y∈W := ball_subset_closedBall Y.2
    have S := (P (e y) ZW u).1
    rw [Hunit] at S
    have G := Real.sqrt_le_sqrt S
    rw [Real.sqrt_mul m0.le,Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] at G
    have uB : ‖u‖≤(Real.sqrt m)⁻¹ := by
      rw [←one_div]
      exact (le_div_iff₀ (Real.sqrt_pos.mpr m0)).mpr (by simpa only [mul_comm] using G)
    have H₁ : ‖fderiv ℝ f (e y)‖≤A := (DD (e y) ZW).trans (le_max_left _ _)
    exact ((fderiv ℝ f (e y)).le_opNorm u).trans (mul_le_mul H₁ uB (norm_nonneg _) A0)
  choose U Uo Up Us C C0 J using localPrice
  obtain ⟨N,cover⟩ := Kc.elim_finite_subcover U Uo (fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,Up ⟨x,X⟩⟩)
  let C₀ := 1+∑ p ∈ N,C p
  have Cpos : 0<C₀ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _=>C0 p)
  refine ⟨C₀,Cpos,fun γ t T γC unit=>?_⟩
  obtain ⟨p,P⟩ := mem_iUnion.mp (cover T)
  obtain ⟨P₀,P₁⟩ := mem_iUnion.mp P
  let e := extChartAt STModel p.val
  let b := e∘γ
  let f := F∘e.symm
  have bs : γ t∈e.source := Us p P₁
  obtain ⟨u,D,Ue⟩ := unit p.val bs
  have B := ((FS p.val).contDiffAt ((isOpen_extChartAt_target p.val).mem_nhds (e.map_source bs))).differentiableAt (by simp)
  have Y : HasDerivAt (f∘b) (fderiv ℝ f (b t) u) t := B.hasFDerivAt.comp_hasDerivAt t D
  have near : (F∘γ)=ᶠ[𝓝 t](f∘b) := by
    filter_upwards [γC.eventually ((isOpen_extChartAt_source p.val).mem_nhds bs)] with s S
    change F (γ s)=F (e.symm (e (γ s)))
    rw [e.left_inv S]
  exact ⟨_,Y.congr_of_eventuallyEq near,(J p (γ t) P₁ u Ue).trans
    ((Finset.single_le_sum (fun j _=>C0 j) P₀).trans (le_add_of_nonneg_left zero_le_one))⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_auxiliary_unit_velocities_bound_same_smooth_observation
