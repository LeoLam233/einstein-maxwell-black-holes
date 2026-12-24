import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
import TOD6_OTHER_END_ACTUAL_COMPACT_ORIGINAL_RADIAL_SCREEN_CLOCKS_HAVE_A_SINGLE_STRICT_POSITIVE_PHYSICAL_COEFFICIENT_READ_FROM_THE_SAME_TIMELIKE_OBSERVER_R3
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_OBSERVER_COMPACT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_OBSERVER_NORMALIZATION
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_FUTURE_R2
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One genuine smooth spacetime observer for the whole compact set, together with the
strict positive, bounded change of speed and its actual physical dual one-form. -/
theorem ClassificationInput.other_end_actual_compact_physical_null_phase_family_pays_its_own_smooth_observer_and_strict_positive_bounded_normalization
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (φ:P→OriginalHorizonPhase M) (hφ:Continuous φ) (O:(p:M)→TVec p) (B:Set M)
    (hU:∀ x:P,φ x∈H.originalAuxUnitNullPhysicalPhase O B) :
    let b:=fun x:P => (φ x).raw.1
    let k:=fun x:P => (φ x).raw.2
    ∃ W:(q:M)→TVec q,(∀ x:P,FutureTimelike H.g H.timeDirection (b x) (W (b x))) ∧
      (∀ p:M,∀ q∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) q) ∧
      let a:=fun x:P => (-1:ℝ)/H.g (b x) (k x) (W (b x))
      Continuous a ∧ ∃ C>0,∀ x:P,0<a x ∧ a x≤C ∧
        H.g (b x) (a x • k x) (a x • k x)=0 ∧
        H.g (b x) (a x • k x) (W (b x))= -1 ∧ (-(H.g (b x) (W (b x)))) (a x • k x)=1 := by
  dsimp only
  let base:=fun y:P => (φ y).raw.1
  let k:=fun y:P => (φ y).raw.2
  have hb : Continuous base := original_horizon_phase_base_continuous.comp hφ
  obtain ⟨W,hTW,hW⟩:=H.horizon_generator_smooth_actual_observer_on_compact (isCompact_range hb)
  have hT (y:P) : FutureTimelike H.g H.timeDirection (base y) (W (base y)) := hTW _ ⟨y,rfl⟩
  refine ⟨W,hT,hW,?_⟩
  let D:=fun y:P => H.g (base y) (k y) (W (base y))
  let a:=fun y:P => (-1:ℝ)/D y
  have hn (y:P) : H.g (base y) (k y) (k y)=0 := (hU y).2.2.1
  have hneg (y:P) : D y<0 := by
    have hu:=H.original_aux_unit_null_physical_phase_future O B (φ y) (hU y)
    have hW':=hT y
    obtain ⟨A,hA⟩:=H.lorentz (base y)
    have hPair:=ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive (H.g (base y)) A hA
      (H.timeDirection (base y)) (k y) (W (base y)) (H.timelike_direction _) hu.1 hu.2 hW'.1.le hW'.2
    apply lt_of_le_of_ne hPair
    intro he
    have hk : k y≠0 := by
      intro h₀
      have hh:=hu.2
      change H.g (base y) (k y) (H.timeDirection (base y))<0 at hh
      have hz : H.g (base y) (k y) (H.timeDirection (base y))=0 :=
        (congrArg (fun v:TVec (base y) => H.g (base y) v (H.timeDirection (base y))) h₀).trans
          (congrArg (fun f:TVec (base y)→L[ℝ]ℝ => f (H.timeDirection (base y))) (H.g (base y)).map_zero)
      exact hh.ne hz
    exact (not_le_of_gt hW'.1) (actualLorentz_causalPerp_nonnegative H.g H.lorentz (base y) (k y) (W (base y)) hk hu.1 he)
  have hWC (p:M) (y:P) (hy:base y∈(extChartAt STModel p).source) :
      ContinuousAt (fun x:P => chartForward p (base x) (W (base x))) y := by
    let e:=extChartAt STModel p
    have hEC : ContinuousAt (fun t:P => e (base t)) y := ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hy)).comp (f:=base) hb.continuousAt
    apply ((hW p _ (e.map_source hy)).continuousAt.comp (f:=fun t:P => e (base t)) hEC).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hy)] with t ht
    change chartForward p (base t) (W (base t))=chartForward p (e.symm (e (base t))) (W (e.symm (e (base t))))
    rw [e.left_inv ht]
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hs : base y∈(extChartAt STModel (base y)).source := mem_extChartAt_source (base y)
    have hk := (H.original_horizon_phase_chart_read_continuousAt (base y) (φ y) hs).snd.comp (f:=φ) hφ.continuousAt
    exact H.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart base k
      (fun x => W (base x)) y (base y) hs hb.continuousAt hk (hWC (base y) y hs)
  have ha : Continuous a := continuous_const.div hD (fun y => (hneg y).ne)
  obtain ⟨C,hC⟩ := (isCompact_range ha).bddAbove
  refine ⟨ha,max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro y
  have hg:=horizon_observer_normalized_generator_exact (H.g (base y)) (k y) (W (base y))
    (actualMetric_symmetry H.g H.lorentz (base y)) (hn y) (hneg y)
  exact ⟨hg.1,(hC ⟨y,rfl⟩).trans (le_max_right _ _),hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_physical_null_phase_family_pays_its_own_smooth_observer_and_strict_positive_bounded_normalization
