import integration_tod3.SpinActualCompactCorrectionsLeaveTheCompleteOriginalDiracAndMaxwellEndFluxUnchangedOnEveryMarkedTail
import integration_tod3.SpinActualCompactPairedTailCancellation
import integration_tod3.SpinActualDoublePhysicalHeightBoundary

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem actual_spin_growing_order_switch_changes_by_only_the_other_half_square_at_every_original_point
    (u w t e z:ℝ) (u0:0≤u) (w0:0≤w) (t1:t≤1):
    |pairedNormalFlux u w t e z-pairedNormalFlux u 0 t e z|≤(2*|e|+|z|)*w:=by
  let m:=max (u-w) (t*(u+w))
  have low:u-w≤m:=le_max_left _ _
  have high:m≤u+w:=max_le (by linarith only [w0]) (mul_le_of_le_one_left (add_nonneg u0 w0) t1)
  have d:|m-u|≤w:=abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩
  have eq:pairedNormalFlux u w t e z-pairedNormalFlux u 0 t e z=2*e*(m-u)-z*w:=by
    simp only [pairedNormalFlux,sub_zero,add_zero,max_eq_left (mul_le_of_le_one_left u0 t1)]
    dsimp [m];ring
  rw [eq]
  calc _≤|2*e*(m-u)|+|z*w|:=abs_sub _ _
       _=2*|e| * |m-u|+|z| * w:=by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg w0,abs_of_pos (by norm_num : (0:ℝ)<2)]
       _≤2*|e| * w+|z| * w:=by
         have he:0≤2*|e|:=mul_nonneg (by norm_num) (abs_nonneg e)
         exact add_le_add (mul_le_mul_of_nonneg_left d he) le_rfl
       _=_:=by ring

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_the_true_selected_order_takes_the_entire_growing_unreflected_rim_plus_only_a_uniformly_vanishing_copy_error
    {Y:Type*} {l:Filter Y} (F:ActualC30RMarkedSpinLift A)
    (τ t s:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x) (ts:restActualSpatialWrittenSmooth A t)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (x x':Y→M)
    (tR:∀ᶠy in l,0≤t (x y) ∧ t (x y)≤1) (C:ℝ)
    (bounded:∀ᶠy in l,|E.pairing s (x y)|≤C ∧ |Z.pairing s (x y)|≤C)
    (empty:∀ᶠy in l,ψ (x' y)=F.realZero (x' y))
    (weight:Tendsto (fun y=>τ (x' y)) l (𝓝 0)):
    let v:=F.markedPhysicalSpinRegularizer τ ψ
    let J:=F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym
    let single:=actualOneOriginalGrowingEndRim F τ t E Z τs τp ts sm sym tr ψ S s
    let folded:=fun y=>pairedNormalFlux (v (x y)^2) (v (x' y)^2) (t (x y)) (E.pairing s (x y)) (Z.pairing s (x y))-J.pairing s (x y)
    Tendsto (fun y=>folded y-single (x y)) l (𝓝 0):=by
  intro v J single folded
  have lim:Tendsto (fun y=>(3*C)*τ (x' y)) l (𝓝 0):=by simpa only [mul_zero] using weight.const_mul (3*C)
  have price:∀ᶠy in l,|folded y-single (x y)|≤3*C*τ (x' y):=by
    filter_upwards [empty,tR,bounded] with y h tr₁ bound
    have w:v (x' y)^2=τ (x' y):=by
      change (f (F.squaredNorm (ψ (x' y))) (τ (x' y)))^2=_
      rw [h,F.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (τp _).le]
    have zero:(actualZeroSpatialDivergenceField A).pairing s (x y)=0:=by
      unfold RestActualSpatialDivergenceField.pairing
      exact map_zero _
    have rr:=actual_paired_physical_height_scalar_read_in_native_coordinates v (fun _=>0) t s (F.actual_marked_positive_regularizer_written_smooth τ ψ τs τp S).1 (fun _=>contDiffOn_const) ts E Z sym tr (x y)
    dsimp only [single,actualOneOriginalGrowingEndRim,actualPhysicalPairedCutoffBoundary,folded]
    change |(_-J.pairing s (x y))-(_-(J.pairing s (x y)+(actualZeroSpatialDivergenceField A).pairing s (x y)))|≤_
    rw [zero,add_zero,sub_sub_sub_cancel_right,rr,zero_pow (by decide : (2:ℕ)≠0)]
    change |pairedNormalFlux (v (x y)^2) (v (x' y)^2) _ _ _-pairedNormalFlux (v (x y)^2) 0 _ _ _|≤_
    rw [w]
    apply (actual_spin_growing_order_switch_changes_by_only_the_other_half_square_at_every_original_point _ _ _ _ _ (sq_nonneg _) (τp _).le tr₁.2).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [bound.1,bound.2]) (τp _).le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _=>abs_nonneg _) price

#print axioms actual_spin_growing_order_switch_changes_by_only_the_other_half_square_at_every_original_point
#print axioms actual_spin_the_true_selected_order_takes_the_entire_growing_unreflected_rim_plus_only_a_uniformly_vanishing_copy_error
end
end EMClassification.Tod3.SpinEnd