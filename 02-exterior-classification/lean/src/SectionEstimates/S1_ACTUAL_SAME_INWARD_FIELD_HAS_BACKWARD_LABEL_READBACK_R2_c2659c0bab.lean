import TOD4_TOD5_S1_ACTUAL_PHYSICAL_INWARD_MOTIONS_THROUGH_ONE_LABEL_AGREE_ON_A_TRUE_POSITIVE_INITIAL_CLOCK
import TOD4_TOD5_S1_ACTUAL_POSITIVE_PHYSICAL_INWARD_FLOW_UNIQUENESS_PASTES_TRUE_NATIVE_CHARTS_R2
import TOD4_TOD5_S1_ACTUAL_INWARD_FLOW_ORIGINAL_LABEL_ENDPOINT_UNIQUENESS_AND_EMBEDDING_R4
import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2900000 in
/-- The same original smooth inward field has forward uniqueness
starting at the same actual label, and backward label readback
from equal interior snapshots. The beginning is one-sided: arbitrary
extensions on the other side of a face are not compared. -/
theorem ClassificationInput.actualS1_original_inward_motion_is_unique_and_interior_snapshots_recover_initial_labels
    (H : ClassificationInput (M:=M) (S:=S)) (r : ℝ) (r0 : 0<r) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let T := Icc (0:ℝ) r
    let t0 : T := ⟨0,le_rfl,r0.le⟩
    ∀ (O : Set L) (v : (x : L)→TVec x.point)
      (a b : T→L) (_ac : Continuous a) (_bc : Continuous b) (f g : ℝ→M),
      (∀ t : T,(a t).point=f t.val ∧ (b t).point=g t.val) →
      (∀ t : T,a t∈O ∧ b t∈O ∧ (0<t.val→(a t).point∈H.outside∧(b t).point∈H.outside)) →
      (∀ t : T,ContinuousAt f t.val ∧ ContinuousAt g t.val) →
      (∀ x∈O,∀ p : M,x.point∈(extChartAt STModel p).source→
        let e := extChartAt STModel p
        ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ 1 A (e x.point) ∧
          (fun y : L=>chartForward p y.point (v y))=ᶠ[𝓝 x](fun y : L=>A (e y.point))) →
      (∀ (t : T) (p : M),(a t).point∈(extChartAt STModel p).source→
        HasDerivAt ((extChartAt STModel p)∘f) (chartForward p (a t).point (v (a t))) t.val) →
      (∀ (t : T) (p : M),(b t).point∈(extChartAt STModel p).source→
        HasDerivAt ((extChartAt STModel p)∘g) (chartForward p (b t).point (v (b t))) t.val) →
      ((a t0=b t0) → ∀ t∈Ioo (0:ℝ) r,f t=g t) ∧
      (∀ t∈Ioo (0:ℝ) r,f t=g t→a t0=b t0) := by
  intro L T t0 O v a b ac bc f g read kept cont smooth fD gD
  let I := Ioo (0:ℝ) r
  have IT : I⊆T := Ioo_subset_Icc_self
  have equalInterior (t : ℝ) (Tt : t∈I) (fg : f t=g t) :
      a ⟨t,IT Tt⟩=b ⟨t,IT Tt⟩ := by
    let z : T := ⟨t,IT Tt⟩
    have E : (a z).point=(b z).point := (read z).1.trans (fg.trans (read z).2.symm)
    have h := (kept z).2.2 Tt.1
    apply original_exterior_side_germs_eq_on_point_and_filter (a z) (b z) E
    rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside _ h.1,
      original_exterior_interior_all_label_filters_are_actual_nhds H.outside _ h.2,E]
  have common (p : M) (l : L) (lO : l∈O) (P : l.point∈(extChartAt STModel p).source) :
      ∃ (A : SpaceTimeModel→SpaceTimeModel) (N : Set L),
        ContDiffAt ℝ 1 A (extChartAt STModel p l.point) ∧ IsOpen N ∧ l∈N ∧
        ∀ y∈N,y.point∈(extChartAt STModel p).source ∧
          chartForward p y.point (v y)=A (extChartAt STModel p y.point) := by
    obtain ⟨A,AS,Q⟩ := smooth l lO p P
    have P' := OriginalExteriorSideGerm.point_continuous.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source p).eventually_mem P)
    obtain ⟨N,K,No,L⟩ := _root_.mem_nhds_iff.mp (P'.and (show ∀ᶠ y in 𝓝 l,
      chartForward p y.point (v y)=A (extChartAt STModel p y.point) from Q))
    exact ⟨A,N,AS,No,L,K⟩
  let cl := actualS1FiniteArcClockClamp r r0.le
  have clc : Continuous cl := (actualS1_finite_arc_clock_clamp_lipschitz r r0.le).continuous
  have clT (t : ℝ) (Tt : t∈T) : cl t=⟨t,Tt⟩ :=
    actualS1_finite_arc_clock_clamp_same_if_inside r r0.le t Tt
  have unique (t : ℝ) (Tt : t∈I) (fg : f t=g t) : EqOn f g I := by
    apply actualS1_physical_inward_curves_are_unique_by_same_native_ode_germs I isOpen_Ioo
      (convex_Ioo _ _).isPreconnected f g
      (fun s S=>(cont ⟨s,IT S⟩).1.continuousWithinAt)
      (fun s S=>(cont ⟨s,IT S⟩).2.continuousWithinAt) _ t Tt fg
    intro s S eq
    let u : T := ⟨s,IT S⟩
    let l := a u
    let p := l.point
    let e := extChartAt STModel p
    have lP : l.point∈e.source := mem_extChartAt_source _
    have eql : l=b u := equalInterior s S eq
    obtain ⟨A,N,AS,No,LN,Nread⟩ := common p l (kept u).1 lP
    refine ⟨p,A,?_,?_,?_⟩
    · exact (read u).1 ▸ lP
    · have E : l.point=f s := (read u).1
      rwa [←E]
    · have fa : ∀ᶠ t in 𝓝 s,a (cl t)∈N := by
        have H := (ac.comp clc).continuousAt.tendsto.eventually
          (show N∈𝓝 (a (cl s)) from by rw [clT s (IT S)]; exact No.mem_nhds LN)
        exact H
      have gb : ∀ᶠ t in 𝓝 s,b (cl t)∈N := by
        have H := (bc.comp clc).continuousAt.tendsto.eventually
          (show N∈𝓝 (b (cl s)) from by rw [clT s (IT S),←eql]; exact No.mem_nhds LN)
        exact H
      filter_upwards [isOpen_Ioo.eventually_mem S,fa,gb] with t T' F' G'
      rw [clT t (IT T')] at F' G'
      let w : T := ⟨t,IT T'⟩
      have pf : f t∈e.source := (read w).1 ▸ (Nread (a w) F').1
      have pg : g t∈e.source := (read w).2 ▸ (Nread (b w) G').1
      refine ⟨pf,pg,?_ ,?_⟩
      · have H := fD w p (Nread (a w) F').1
        rw [(Nread (a w) F').2,(read w).1] at H
        exact H
      · have H := gD w p (Nread (b w) G').1
        rw [(Nread (b w) G').2,(read w).2] at H
        exact H
  constructor
  · intro J
    let l := a t0
    let p := l.point
    let e := extChartAt STModel p
    have lP : l.point∈e.source := mem_extChartAt_source _
    obtain ⟨A,N,AS,No,LN,Nread⟩ := common p l (kept t0).1 lP
    have n1 : a ⁻¹' N∈𝓝 t0 := ac.continuousAt.tendsto (No.mem_nhds LN)
    have BN : b t0∈N := J ▸ LN
    have n2 : b ⁻¹' N∈𝓝 t0 := bc.continuousAt.tendsto (No.mem_nhds BN)
    obtain ⟨ρ,ρ0,room⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem n1 n2)
    let d := min ρ r
    have d0 : 0<d := lt_min ρ0 r0
    have dr : d≤r := min_le_right _ _
    have sub : Icc (0:ℝ) d⊆T := Icc_subset_Icc_right dr
    have same (t : ℝ) (Tt : t∈Icc (0:ℝ) d) : a ⟨t,sub Tt⟩∈N∧b ⟨t,sub Tt⟩∈N := by
      apply room
      change dist t 0≤ρ
      rw [Real.dist_eq,sub_zero,abs_of_nonneg Tt.1]
      exact Tt.2.trans (min_le_left _ _)
    have fj (t : ℝ) (Tt : t∈Icc (0:ℝ) d) : HasDerivAt (e∘f) (A (e (f t))) t := by
      let w : T := ⟨t,sub Tt⟩
      have R := Nread (a w) (same t Tt).1
      have G := fD w p R.1
      rw [R.2,(read w).1] at G
      exact G
    have gj (t : ℝ) (Tt : t∈Icc (0:ℝ) d) : HasDerivAt (e∘g) (A (e (g t))) t := by
      let w : T := ⟨t,sub Tt⟩
      have R := Nread (b w) (same t Tt).2
      have G := gD w p R.1
      rw [R.2,(read w).2] at G
      exact G
    have E : f 0=g 0 := (read t0).1.symm.trans ((congrArg OriginalExteriorSideGerm.point J).trans (read t0).2)
    have AS' : ContDiffAt ℝ 1 A ((e∘f) 0) := by
      have E' : l.point=f 0 := (read t0).1
      simpa only [Function.comp_apply,←E'] using AS
    obtain ⟨s,s0,sd,eq⟩ := actualS1_same_native_inward_extensions_agree_on_a_positive_initial_clock
      A (e∘f) (e∘g) d d0 (congrArg e E) AS'
      ((fj 0 ⟨le_rfl,d0.le⟩).continuousAt.continuousWithinAt)
      ((gj 0 ⟨le_rfl,d0.le⟩).continuousAt.continuousWithinAt) fj gj
    let j := s/2
    have j0 : 0<j := half_pos s0
    have jd : j≤d := (half_lt_self s0).le.trans sd
    let w : T := ⟨j,j0.le,jd.trans dr⟩
    have pf : f j∈e.source := (read w).1 ▸ (Nread _ (same j ⟨j0.le,jd⟩).1).1
    have pg : g j∈e.source := (read w).2 ▸ (Nread _ (same j ⟨j0.le,jd⟩).2).1
    exact unique j ⟨j0,((half_lt_self s0).trans_le sd).trans_le dr⟩
      (e.injOn pf pg (eq ⟨j0.le,(half_lt_self s0).le⟩))
  · intro t Tt eq
    have q := unique t Tt eq
    have near : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈I := by
      have P : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
      have Q : ∀ᶠ t in 𝓝 (0:ℝ),t<r := Iio_mem_nhds r0
      exact P.and (Q.filter_mono nhdsWithin_le_nhds)
    have readback : ∀ᶠ t in 𝓝[>] (0:ℝ),
        (a (cl t)).point∈H.outside ∧ (a (cl t)).point=(b (cl t)).point := by
      filter_upwards [near] with u U
      rw [clT u (IT U)]
      let w : T := ⟨u,IT U⟩
      exact ⟨((kept w).2.2 U.1).1,(read w).1.trans ((q U).trans (read w).2.symm)⟩
    have E := H.actualS1_true_inward_flow_limits_recover_same_initial_original_label
      (a∘cl) (b∘cl) (ac.comp clc).continuousAt (bc.comp clc).continuousAt readback
    simpa only [Function.comp_apply,clT 0 t0.property] using E

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_inward_motion_is_unique_and_interior_snapshots_recover_initial_labels
