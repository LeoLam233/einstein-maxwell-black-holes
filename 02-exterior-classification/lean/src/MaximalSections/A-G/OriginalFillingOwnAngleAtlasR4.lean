import C30RTod5OneFinitePhysicalAngleReserve
import C30RTod5JointPhysicalADMAtlas

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

theorem c30rTod5_the_actual_ADM_family_preserves_its_original_clock_square_in_every_native_room
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (z : SpaceTimeModel) (Z : (actualAxisRepack z).2∈(A.chart p).target) :
    ((D.metricAt s p z)⁻¹) 0 0=((D.metricAt 0 p (actualFillingNativeADMRead p (actualAxisRepack z).2))⁻¹) 0 0 := by
  let y := (actualAxisRepack z).2
  have U := isUnit_iff_ne_zero.mpr (D.negative p y Z).ne
  rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
  change ((actualFillingADMShiftMatrix (D.metric p y) (D.shift p y) s)⁻¹) 0 0 =
    ((actualFillingADMShiftMatrix (D.metric p y) (D.shift p y) 0)⁻¹) 0 0
  rw [(actualFilling_shift_same_true_density_and_inverse_time_slot (D.metric p y) (D.shift p y) s U).2 0 0,
    (actualFilling_shift_same_true_density_and_inverse_time_slot (D.metric p y) (D.shift p y) 0 U).2 0 0]
  simp only [actualFillingADMSpatialShift,Fin.cases_zero,mul_zero,zero_mul,sub_zero,add_zero]

-- The coefficient tensor is read through the exact joint physical room;
-- dependent conclusions below need only its displayed named slot.
attribute [local irreducible] ActualFillingNativeADMAtlas.metricAt
  actualFillingADMShiftMatrix actualRankMetric

set_option diagnostics true in
/-- The original compact topology produces its own finite buffered
atlas for the old weighted estimate. Its domain is the genuine
bounded height tube, not a separate compactness hypothesis on the
metric of the unknown maximal graph. The parameter and all real
clock origins share the very same constants. -/
theorem c30rTod5_one_fixed_original_fill_produces_the_uniform_weighted_price_for_its_entire_true_height_tube
    [CompactSpace B] (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (J : Set ℝ) (Jc : IsCompact J) (lo hi : ℝ) :
    ∃ a b L : ℝ,0≤a ∧ 0≤b ∧ 0<L ∧ ∀ x : B,∃ p : B,
      ∀ᶠ q in 𝓝 x, q∈(A.chart p).source ∧
        ∀ s∈J,∀ h∈Icc lo hi,∀ c : ℝ,
          C30RLead14OriginalWeightedReserve (D.metricAt s p) (fun z=>axisRead 0 z+c)
            (actualAxisRepack.symm (h,A.chart p q)) a b 1 L := by
  classical
  have roots (p : B) : ∃ r>0,ball (A.chart p p) r⊆(A.chart p).target :=
    Metric.mem_nhds_iff.mp ((A.chart p).open_target.mem_nhds ((A.chart p).map_source (A.memSource p)))
  choose r pos room using roots
  let V (p : B) : Set B := (A.chart p).source∩(A.chart p) ⁻¹' ball (A.chart p p) (r p/2)
  have Vo (p : B) : IsOpen (V p) :=
    (A.chart p).continuousOn.isOpen_inter_preimage (A.chart p).open_source isOpen_ball
  have Vi (p : B) : p∈V p :=
    ⟨A.memSource p,mem_ball_self (half_pos (pos p))⟩
  obtain ⟨N,Ncov⟩ := isCompact_univ.elim_finite_subcover V Vo
    (fun p _=>mem_iUnion.mpr ⟨p,Vi p⟩)
  let E (i : N) : Set SpaceModel := closedBall (A.chart i.val i.val) (r i.val/2)
  have Ec (i : N) : IsCompact (E i) := isCompact_closedBall _ _
  have Et (i : N) : E i⊆(A.chart i.val).target :=
    (closedBall_subset_ball (by linarith only [pos i.val])).trans (room i.val)
  let G (i : N) (s : ℝ) := D.metricAt s i.val
  let O (i : N) := C30RLead14ActualStationaryChartRoom A i.val
  let K (i : N) : Set (ℝ×SpaceTimeModel) := J×ˢ (actualAxisRepack.symm '' (Icc lo hi×ˢE i))
  have Kc (i : N) : IsCompact (K i) :=
    Jc.prod ((isCompact_Icc.prod (Ec i)).image actualAxisRepack.symm.continuous)
  have Ko (i : N) : K i⊆O i := by
    rintro ⟨s,z⟩ ⟨S,⟨w,W,wr⟩⟩
    change (actualAxisRepack z).2∈(A.chart i.val).target
    have read : actualAxisRepack.symm w=z := wr
    rw [←read,ContinuousLinearEquiv.apply_symm_apply]
    exact Et i W.2
  have registered (i : N) :
      IsOpen (O i) ∧
      (∀ a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G i z.1 z.2 a b) (O i)) ∧
      (∀ z∈O i,(G i z.1 z.2).det<0) := by
    have h := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor i.val
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have units (i : N) (z : ℝ×SpaceTimeModel) (Z : z∈O i) : IsUnit (G i z.1 z.2).det :=
    isUnit_iff_ne_zero.mpr ((registered i).2.2 z Z).ne
  have U (i : N) (z : ℝ×SpaceTimeModel) (Z : z∈O i) :
      ((G i z.1 z.2)⁻¹) 0 0<0 := by
    change ((D.metricAt z.1 i.val z.2)⁻¹) 0 0<0
    rw [c30rTod5_the_actual_ADM_family_preserves_its_original_clock_square_in_every_native_room A D _ _ _ Z]
    exact time i.val (actualAxisRepack z.2).2 Z
  obtain ⟨a,b,L,a0,b0,L0,all⟩ :=
    c30rTod5_a_finite_family_of_actual_compact_rooms_gives_one_graph_independent_temporal_reserve G O K
      (fun i=>(registered i).1) Kc Ko (fun i=>(registered i).2.1)
      units U
  refine ⟨a,b,L,a0,b0,L0,?_⟩
  intro x
  obtain ⟨p,M⟩ := mem_iUnion.mp (Ncov (mem_univ x))
  obtain ⟨pi,P⟩ := mem_iUnion.mp M
  let i : N := ⟨p,pi⟩
  refine ⟨p,((Vo p).eventually_mem P).mono ?_⟩
  intro q Q
  refine ⟨Q.1,?_⟩
  intro s S h H c
  have Z : (s,actualAxisRepack.symm (h,A.chart p q))∈K i :=
    ⟨S,⟨(h,A.chart p q),⟨H,ball_subset_closedBall Q.2⟩,rfl⟩⟩
  have A₀ : C30RLead14OriginalWeightedReserve (G i s) (fun z=>axisRead 0 z+c)
      (actualAxisRepack.symm (h,A.chart p q)) a b 1 L :=
    all c i (s,actualAxisRepack.symm (h,A.chart p q)) Z
  exact A₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_fixed_original_fill_produces_the_uniform_weighted_price_for_its_entire_true_height_tube
