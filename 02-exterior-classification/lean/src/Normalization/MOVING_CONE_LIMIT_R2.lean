import NORMALIZATION_OPPOSITE_AXIS_LIMITS
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! The old limit adapter used pointwise flat causality as a
precondition. The physical hypothesis is instead future causality
for the moving h-frame. Only the LIMIT is in the flat cone; a
near-null timelike vector need not be pointwise flat-causal. -/
namespace EMClassification
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 4300000

def normActualMovingFrameQuadratic (h : Matrix (Fin 3) (Fin 3) ℝ)
    (u : SpaceTimeModel) : ℝ := -u 0*u 0+∑i,∑j,h i j*u i.succ*u j.succ

theorem norm_moving_frame_flat_quadratic (u : SpaceTimeModel) :
    normActualMovingFrameQuadratic (fun i j=>if i=j then 1 else 0) u=killingTailFlatPair u u := by
  unfold normActualMovingFrameQuadratic killingTailFlatPair
  simp [ite_mul]

theorem norm_moving_actual_causal_cone_at_limit
    (h : ℝ→Matrix (Fin 3) (Fin 3) ℝ) (X : ℝ→SpaceTimeModel) (z : SpaceTimeModel)
    (h0 : ∀i j,Tendsto (fun r=>h r i j) atTop (𝓝 (if i=j then 1 else 0)))
    (lim : Tendsto X atTop (𝓝 z))
    (actual : ∀ᶠ r in atTop,0≤X r 0 ∧ normActualMovingFrameQuadratic (h r) (X r)≤0) :
    killingTailWeakFuture z := by
  have comp (i : Ix4) : Tendsto (fun r=>X r i) atTop (𝓝 (z i)) :=
    (axisRead i).continuous.continuousAt.tendsto.comp lim
  have g : Tendsto (fun r=>normActualMovingFrameQuadratic (h r) (X r)) atTop
      (𝓝 (normActualMovingFrameQuadratic (fun i j=>if i=j then 1 else 0) z)) := by
    unfold normActualMovingFrameQuadratic
    exact ((comp 0).neg.mul (comp 0)).add
      (tendsto_finsetSum _ (fun i _=> tendsto_finsetSum _
        (fun j _=>((h0 i j).mul (comp i.succ)).mul (comp j.succ))))
  have hZ : normActualMovingFrameQuadratic (fun i j=>if i=j then 1 else 0) z≤0 :=
    le_of_tendsto g (actual.mono (fun _ r=>r.2))
  rw [norm_moving_frame_flat_quadratic] at hZ
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (comp 0) (actual.mono (fun _ r=>r.1)),hZ⟩

theorem norm_actual_opposite_moving_cone_zero
    (L : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (skew : ∀ v w,killingTailFlatPair (L v) w+killingTailFlatPair v (L w)=0)
    (X Y : Fin 3→ℝ→SpaceTimeModel) (hX hY : Fin 3→ℝ→Matrix (Fin 3) (Fin 3) ℝ)
    (hx : ∀a i j,Tendsto (fun r=>hX a r i j) atTop (𝓝 (if i=j then 1 else 0)))
    (hy : ∀a i j,Tendsto (fun r=>hY a r i j) atTop (𝓝 (if i=j then 1 else 0)))
    (xlim : ∀a,Tendsto (X a) atTop (𝓝 (L (eAxis a.succ))))
    (ylim : ∀a,Tendsto (Y a) atTop (𝓝 (-L (eAxis a.succ))))
    (ca : ∀a,∀ᶠ r in atTop,0≤X a r 0 ∧ normActualMovingFrameQuadratic (hX a r) (X a r)≤0)
    (cb : ∀a,∀ᶠ r in atTop,0≤Y a r 0 ∧ normActualMovingFrameQuadratic (hY a r) (Y a r)≤0) :
    L=0 := by
  apply killingTail_skew_spatial_zero L skew
  intro a
  exact killingTail_opposite_future_zero
    (norm_moving_actual_causal_cone_at_limit (hX a) (X a) _ (hx a) (xlim a) (ca a))
    (norm_moving_actual_causal_cone_at_limit (hY a) (Y a) _ (hy a) (ylim a) (cb a))

end
end EMClassification
#print axioms EMClassification.norm_moving_actual_causal_cone_at_limit
#print axioms EMClassification.norm_actual_opposite_moving_cone_zero

