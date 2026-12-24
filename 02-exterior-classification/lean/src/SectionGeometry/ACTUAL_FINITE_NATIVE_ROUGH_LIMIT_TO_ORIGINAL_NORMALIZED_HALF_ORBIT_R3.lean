import TOD4_S1_ACTUAL_ROUGH_LIMIT_SELECTS_OWN_OLD_CUT_NORMAL_WINDOW_R4
import TOD4_S1_ACTUAL_COMMON_ROUGH_CLOCK_PRICE_FROM_NATIVE_GEOMETRY

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff Interval
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1400000 in
/-- A finite native description of the same original compact rough
limit suffices to produce its genuine normalized physical half-orbit.
The positive speed comparison and every actual normal arc window are
produced from the same clock chords, physical metric and rough jets. -/
theorem ClassificationInput.actualS1_original_finite_native_rough_limit_produces_true_unit_half_orbit
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (K : Set M) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (γ : ℝ→M) (C : Continuous γ)
    (base : ∀ s≥0,γ s∈K)
    (old : ∀ s≥0,γ s∈closure (range H.cut.inclusion))
    {I : Type*} [Fintype I] (p : I→M) (U : I→Set ℝ) (Uo : ∀ i,IsOpen (U i))
    (cover : ∀ s>0,∃ i,s∈U i)
    (src : ∀ i t,t∈U i→γ t∈(extChartAt STModel (p i)).source)
    (W : I→Set SpaceTimeModel)
    (into : ∀ i,MapsTo ((extChartAt STModel (p i))∘γ) (U i) (W i))
    (aux : ∀ i,ContinuousOn (H.originalAuxiliaryNullMetric V (p i)) (W i))
    (lip : ∀ i,∃ L : NNReal,LipschitzOnWith L ((extChartAt STModel (p i))∘γ) (U i))
    (ell : I→SpaceTimeModel→L[ℝ]ℝ) (m α β : I→ℝ)
    (m0 : ∀ i,0<m i) (α0 : ∀ i,0<α i) (β0 : ∀ i,0<β i)
    (price : ∀ i,∀ t∈U i,∀ w : SpaceTimeModel,
      let b := (extChartAt STModel (p i))∘γ
      α i*‖w‖^2≤H.originalAuxiliaryNullMetric V (p i) (b t) w w ∧
      H.originalAuxiliaryNullMetric V (p i) (b t) w w≤β i*‖w‖^2)
    (chord : ∀ i,∀ t∈U i,∃ r>0, ∀ s∈ball t r,∀ q∈ball t r,s≤q→
      m i*(q-s)≤ell i (extChartAt STModel (p i) (γ q)-extChartAt STModel (p i) (γ s)))
    (jet : ∀ i,∀ᵐ s ∂(volume : Measure ℝ),s∈U i →
      let b := (extChartAt STModel (p i))∘γ
      DifferentiableAt ℝ b s ∧ ChartCausal (coordTensor H.g (p i))
        (writtenTime H.timeDirection (p i)) (b s) (deriv b s)) :
    ∃ c : ℝ→M×SpaceTimeModel,
      (∀ t≥0,(c t).1∈closure (range H.cut.inclusion)) ∧
      (∀ t≥0,H.OriginalNormalizedNullAt V c t) ∧
      (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) := by
  let e := fun i=>(extChartAt STModel (p i))∘γ
  let d := fun i t=>Real.sqrt (H.originalAuxiliaryNullMetric V (p i) (e i t) (deriv (e i) t) (deriv (e i) t))
  have P (i : I) : ∃ c>0,∃ C≥0,∀ᵐ t ∂(volume : Measure ℝ),t∈U i→c≤d i t ∧ d i t≤C := by
    obtain ⟨L,LL⟩ := lip i
    exact Tod4.actualS1_native_return_room_local_chords_pay_a_e_positive_auxiliary_speed
      (H.originalAuxiliaryNullMetric V (p i)) (e i) (U i) (Uo i) L LL (ell i) (m i) (α i) (β i)
      (m0 i) (α0 i) (β0 i) (chord i) (price i)
  obtain ⟨a,a0,b,ab,abD⟩ := Tod4.actualS1_finite_native_rooms_have_one_common_a_e_arclength_price U d P
  have windows (t : ℝ) (T : 0<t) : Nonempty (ActualS1SameOldCutNativeRoughWindow H V γ t) := by
    obtain ⟨i,I⟩ := cover t T
    obtain ⟨r,r0,R⟩ := chord i t I
    obtain ⟨L,LL⟩ := lip i
    let O := U i∩ball t r
    have S : t∈O := ⟨I,mem_ball_self r0⟩
    have J : ∀ᵐ s ∂(volume : Measure ℝ),s∈O →
        DifferentiableAt ℝ (e i) s ∧ ChartCausal (coordTensor H.g (p i))
          (writtenTime H.timeDirection (p i)) (e i s) (deriv (e i) s) :=
      (jet i).mono fun s A S=>A S.1
    exact H.actualS1_same_rough_limit_produces_own_original_normal_window V VS γ C t T
      (KT _ (base _ T.le)) (p i) O ((Uo i).inter isOpen_ball) S
      (fun s S=>src i s S.1) L (LL.mono inter_subset_left) J (ell i) (m i) (m0 i)
      (fun s S q Q h=>R s S.2 q Q.2 h)
  obtain ⟨ρ,F,ψ,_ρM,F0,FM,_L,R,_Fdiff,c,same,N,P⟩ :=
    H.actualS1_one_global_original_clock_lifts_same_old_cut_rough_half_line V K KT VS γ C
      base old p U Uo cover src W into aux lip a b a0 ab abD windows
  refine ⟨c,fun t T=>?_,N,P⟩
  have Q : 0≤ψ (t+1) := by
    apply FM.le_iff_le.mp
    rw [F0,R]
    linarith only [T]
  rw [same t T]
  exact old _ Q

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_finite_native_rough_limit_produces_true_unit_half_orbit
