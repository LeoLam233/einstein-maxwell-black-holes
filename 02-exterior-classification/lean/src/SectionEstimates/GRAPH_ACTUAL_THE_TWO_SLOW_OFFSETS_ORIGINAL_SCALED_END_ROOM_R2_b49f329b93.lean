import TOD4_STATIONARY_END_TIME_SOFT_MATCH_DERIVATIVE_R2
import TOD4_STATIONARY_END_TIME_ACTUAL_SLOW_OFFSETS_R3
import TOD4_STATIONARY_CORE_ACTUAL_AFFINE_TIME_MOVES_ORIGINAL_NULL_TEMPORALITY_R3
import DOC_ACTUAL_FLOWBOX_JOINT_DERIVATIVE

open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification
open Tod4
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The rescaling is the actual component re-expression in the chosen
physical coframe. It may depend on the original spacetime event.
No uniformity in unscaled normal coordinates is being supposed. -/
def actualGraphWriteOwnEndClock (p : M) (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (u : M→ℝ)
    (z : SpaceTimeModel) : ℝ :=
  let e := extChartAt STModel p
  u (e.symm (e p+L z))

def ClassificationInput.actualGraphOwnScaledTemporalCone (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) : Set (SpaceTimeModel→L[ℝ]ℝ) :=
  {P | ∀ w : TVec p,FutureCausal H.g H.timeDirection p w→
    0<P (L.symm (chartForward p p w))}

set_option maxHeartbeats 10500000 in
/-- The chart-rescaled derivative tested here is the derivative
of the same original scalar, including its true temporal direction.
The last equality also fixes the signs when read at past end rooms. -/
theorem actualGraph_original_end_clock_written_in_a_true_scaled_frame
    (p : M) (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (u : M→ℝ)
    (du : MDifferentiableAt STModel RModel u p) :
    DifferentiableAt ℝ (actualGraphWriteOwnEndClock p L u) 0 ∧
      (actualGraphWriteOwnEndClock p L u) 0=u p ∧
      ∀ w : TVec p,
        fderiv ℝ (actualGraphWriteOwnEndClock p L u) 0 (L.symm (chartForward p p w))=
          actualStationaryRealTangent (mfderiv STModel RModel u p w) := by
  let e := extChartAt STModel p
  let z := e p
  have src : p∈e.source := mem_extChartAt_source p
  have target : z∈e.target := e.map_source src
  have ez : e.symm z=p := e.left_inv src
  have eS : ContMDiffAt STModel STModel ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm (I:=STModel) (x:=p) (n:=∞)).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds target)
  have eD : MDifferentiableAt STModel STModel e.symm z := eS.mdifferentiableAt (by simp)
  have uD : MDifferentiableAt STModel RModel u (e.symm z) := by rw [ez];exact du
  have G : DifferentiableAt ℝ (u∘e.symm) z :=
    mdifferentiableAt_iff_differentiableAt.mp (uD.comp z eD)
  let F : SpaceTimeModel→SpaceTimeModel := fun v=>z+L v
  have F0 : F 0=z := by change z+L 0=z; rw [map_zero,add_zero]
  have FD : HasFDerivAt F L.toContinuousLinearMap 0 :=
    L.toContinuousLinearMap.hasFDerivAt.const_add z
  have J : HasFDerivAt (actualGraphWriteOwnEndClock p L u)
      ((fderiv ℝ (u∘e.symm) z).comp L.toContinuousLinearMap) 0 := by
    have g : HasFDerivAt (u∘e.symm) (fderiv ℝ (u∘e.symm) z) (F 0) := by
      rw [F0]
      exact G.hasFDerivAt
    exact g.comp 0 FD
  refine ⟨J.differentiableAt,?_ ,?_⟩
  · change u (e.symm (F 0))=u p
    rw [F0,ez]
  · intro w
    rw [J.fderiv]
    change fderiv ℝ (u∘e.symm) z (L (L.symm (chartForward p p w)))=_
    rw [L.apply_symm_apply]
    have D := congrArg (fun A : SpaceTimeModel→L[ℝ] TangentSpace RModel (u (e.symm z))=>
      actualStationaryRealTangent (A (chartForward p p w))) (mfderiv_comp z uD eD)
    rw [mfderiv_eq_fderiv] at D
    change fderiv ℝ (u∘e.symm) z (chartForward p p w)=
      actualStationaryRealTangent (mfderiv STModel RModel u (e.symm z) (mfderiv STModel STModel e.symm z (chartForward p p w))) at D
    have backward : mfderiv STModel STModel e.symm z (chartForward p p w)=w :=
      chartBackward_forward p p src w
    rw [backward,ez] at D
    exact D

theorem ClassificationInput.actualGraph_own_rescaled_physical_temporal_cone_is_convex
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    Convex ℝ (H.actualGraphOwnScaledTemporalCone p L) := by
  intro U hU V hV a b a0 b0 sum w fw
  change 0<a*U (L.symm (chartForward p p w))+b*V (L.symm (chartForward p p w))
  have u := hU w fw
  have v := hV w fw
  by_cases ap : 0<a
  · exact add_pos_of_pos_of_nonneg (mul_pos ap u) (mul_nonneg b0 v.le)
  · have bp : 0<b := by linarith only [a0,b0,sum,le_of_not_gt ap]
    exact add_pos_of_nonneg_of_pos (mul_nonneg a0 u.le) (mul_pos bp v)

set_option maxHeartbeats 14000000 in
/-- The actual physical input is just the aperture of the same t
covector, and the norm ratio for its own logarithmic radial
covector. Slow offsets preserve the genuine original future cone.
The exact iterated smooth extremum retains it, with no assumption
that the stationary vertical is timelike. -/
theorem ClassificationInput.actualGraph_the_original_scaled_end_room_preserves_its_temporality_under_one_exact_core_end_matching
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (t u ℓ : M→ℝ) (a b : ℝ→ℝ)
    (tD : MDifferentiableAt STModel RModel t p) (uD : MDifferentiableAt STModel RModel u p)
    (ℓD : MDifferentiableAt STModel RModel ℓ p)
    (aD : DifferentiableAt ℝ a (ℓ p)) (bD : DifferentiableAt ℝ b (ℓ p))
    (tC : ∀ w : TVec p,FutureCausal H.g H.timeDirection p w→
      0<actualStationaryRealTangent (mfderiv STModel RModel t p w))
    (uC : ∀ w : TVec p,FutureCausal H.g H.timeDirection p w→
      0<actualStationaryRealTangent (mfderiv STModel RModel u p w))
    (c C : ℝ) (cp : 0<c) (Cp : 0<C) :
    let T := fderiv ℝ (actualGraphWriteOwnEndClock p L t) 0
    let R := fderiv ℝ (actualGraphWriteOwnEndClock p L ℓ) 0
    Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p L→‖R‖≤C*‖T‖→
    |deriv a (ℓ p)|<c/(2*C)→|deriv b (ℓ p)|<c/(2*C)→
    ∀ (m : ActualStationarySmoothAbs) (w : TVec p),FutureCausal H.g H.timeDirection p w→
      0<actualStationaryRealTangent
        (mfderiv STModel RModel (fun q=>m.matchTime (t q) (u q) (a (ℓ q)) (b (ℓ q))) p w) := by
  intro T R cap ratio smalla smallb m
  obtain ⟨tS,_,tRead⟩ := actualGraph_original_end_clock_written_in_a_true_scaled_frame p L t tD
  obtain ⟨uS,_,uRead⟩ := actualGraph_original_end_clock_written_in_a_true_scaled_frame p L u uD
  obtain ⟨rS,r0,_⟩ := actualGraph_original_end_clock_written_in_a_true_scaled_frame p L ℓ ℓD
  let Kit := H.actualGraphOwnScaledTemporalCone p L
  have cv : Convex ℝ Kit := H.actualGraph_own_rescaled_physical_temporal_cone_is_convex p L
  have Tin : T∈Kit := fun w W=>(tRead w).symm ▸ tC w W
  have UC : fderiv ℝ (actualGraphWriteOwnEndClock p L u) 0∈Kit := fun w W=>(uRead w).symm ▸ uC w W
  have T0 : 0<‖T‖ := by
    apply norm_pos_iff.mpr
    intro E
    have V : FutureCausal H.g H.timeDirection p (H.timeDirection p) :=
      ⟨(H.timelike_direction p).le,H.timelike_direction p⟩
    have R' := Tin (H.timeDirection p) V
    rw [E] at R'
    exact (lt_irrefl (0:ℝ)) (by simpa only [zero_apply] using R')
  let α := a∘actualGraphWriteOwnEndClock p L ℓ
  let β := b∘actualGraphWriteOwnEndClock p L ℓ
  have Ha : HasFDerivAt α ((deriv a (ℓ p)) • R) 0 := by
    have A : HasDerivAt a (deriv a (ℓ p)) ((actualGraphWriteOwnEndClock p L ℓ) 0) := by
      rw [r0];exact aD.hasDerivAt
    exact A.comp_hasFDerivAt 0 rS.hasFDerivAt
  have Hb : HasFDerivAt β ((deriv b (ℓ p)) • R) 0 := by
    have B : HasDerivAt b (deriv b (ℓ p)) ((actualGraphWriteOwnEndClock p L ℓ) 0) := by
      rw [r0];exact bD.hasDerivAt
    exact B.comp_hasFDerivAt 0 rS.hasFDerivAt
  have SA : fderiv ℝ (fun z=>actualGraphWriteOwnEndClock p L t z+α z) 0∈Kit := by
    change fderiv ℝ (actualGraphWriteOwnEndClock p L t + α) 0∈Kit
    rw [(tS.hasFDerivAt.add Ha).fderiv]
    exact actualStationary_end_time_small_offset_preserves_same_cone Kit T R c C _ T0 cp Cp cap ratio smalla
  have SB : fderiv ℝ (fun z=>actualGraphWriteOwnEndClock p L t z+β z) 0∈Kit := by
    change fderiv ℝ (actualGraphWriteOwnEndClock p L t + β) 0∈Kit
    rw [(tS.hasFDerivAt.add Hb).fderiv]
    exact actualStationary_end_time_small_offset_preserves_same_cone Kit T R c C _ T0 cp Cp cap ratio smallb
  let g (q : M) := m.matchTime (t q) (u q) (a (ℓ q)) (b (ℓ q))
  have I (c : ℝ→ℝ) (D : DifferentiableAt ℝ c (ℓ p)) : MDifferentiableAt STModel RModel (c∘ℓ) p :=
    D.mdifferentiableAt.comp p ℓD
  have sm (f g : M→ℝ) (F : MDifferentiableAt STModel RModel f p)
      (G : MDifferentiableAt STModel RModel g p) :
      MDifferentiableAt STModel RModel (fun q=>m.softMax (f q) (g q)) p := by
    have V : MDifferentiableAt RModel RModel m.value (f p-g p) :=
      (m.hasDeriv _).differentiableAt.mdifferentiableAt
    have K : MDifferentiableAt RModel RModel (fun r : ℝ=>r/2)
        ((f p+g p)+m.value (f p-g p)) :=
      (((hasDerivAt_id _).div_const 2).differentiableAt).mdifferentiableAt
    exact K.comp p ((F.add G).add (V.comp p (F.sub G)))
  have minD : MDifferentiableAt STModel RModel (fun q=>m.softMin (u q) (t q+b (ℓ q))) p :=
    (sm _ _ uD.neg (tD.add (I b bD)).neg).neg
  have gD : MDifferentiableAt STModel RModel g p := sm _ _ (tD.add (I a aD)) minD
  have W := m.matchTime_fderiv_preserves_same_temporal_cone tS uS Ha.differentiableAt Hb.differentiableAt Kit cv SA SB UC
  have WG : fderiv ℝ (actualGraphWriteOwnEndClock p L g) 0∈Kit := W
  intro w Hw
  rw [←(actualGraph_original_end_clock_written_in_a_true_scaled_frame p L g gD).2.2 w]
  exact WG w Hw

end
end EMClassification
#print axioms EMClassification.actualGraph_original_end_clock_written_in_a_true_scaled_frame
#print axioms EMClassification.ClassificationInput.actualGraph_own_rescaled_physical_temporal_cone_is_convex
#print axioms EMClassification.ClassificationInput.actualGraph_the_original_scaled_end_room_preserves_its_temporality_under_one_exact_core_end_matching
