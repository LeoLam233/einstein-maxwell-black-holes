import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3
import TOD6_HORIZON_ACTUAL_NORMAL_AC_TRACE
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.WithLp

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A genuine Lipschitz chart window is almost everywhere differentiable
at its ordinary interior times. The global Lipschitz extension clamps
only the two time endpoints, not any physical values inside the window. -/
theorem actualS1_native_ae_derivative_from_same_closed_window
    (b : ℝ→SpaceTimeModel) (a d : ℝ) (ad : a≤d) (K : NNReal)
    (B : LipschitzOnWith K b (Icc a d)) :
    ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo a d→DifferentiableAt ℝ b t := by
  let D := d-a
  have D0 : 0≤D := sub_nonneg.mpr ad
  let j := fun t : ℝ=>actualS1FiniteArcClockClamp D D0 (t-a)
  let f := fun t : ℝ=>a+(j t).val
  have F (t : ℝ) : f t∈Icc a d := by
    have H := (j t).property
    refine ⟨?_,?_⟩ <;> dsimp only [f,D] at * <;> linarith only [H.1,H.2]
  have E (t : ℝ) (T : t∈Icc a d) : f t=t := by
    have H : t-a∈Icc (0:ℝ) D := ⟨sub_nonneg.mpr T.1,sub_le_sub_right T.2 a⟩
    have J := actualS1_finite_arc_clock_clamp_same_if_inside D D0 (t-a) H
    change a+(actualS1FiniteArcClockClamp D D0 (t-a)).val=t
    rw [J]
    change a+(t-a)=t
    ring
  have FL : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have L := (actualS1_finite_arc_clock_clamp_lipschitz D D0).dist_le_mul (s-a) (t-a)
    change dist (j s).val (j t).val ≤ (1:ℝ)*dist (s-a) (t-a) at L
    have D₁ : dist (f s) (f t)=dist (j s).val (j t).val := by
      rw [Real.dist_eq,Real.dist_eq]
      congr 1
      dsimp only [f]
      ring
    have D₂ : dist (s-a) (t-a)=dist s t := by
      rw [Real.dist_eq,Real.dist_eq]
      congr 1
      ring
    rw [D₁,NNReal.coe_one]
    exact D₂ ▸ L
  have bc : LipschitzWith K (b∘f) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    calc
      _≤(K:ℝ)*dist (f s) (f t) := B.dist_le_mul _ (F s) _ (F t)
      _≤_ := mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one,one_mul] using FL.dist_le_mul s t) (NNReal.coe_nonneg _)
  let ℓ (i : Ix4) : SpaceTimeModel→L[ℝ]ℝ := EuclideanSpace.proj i
  have Dcoord (i : Ix4) : ∀ᵐ t ∂(volume : Measure ℝ),
      DifferentiableAt ℝ (fun s=>(b (f s)) i) t :=
    ((ℓ i).lipschitzWith.comp bc).ae_differentiableAt_of_real (μ:=(volume : Measure ℝ))
  have Dall : ∀ᵐ t ∂(volume : Measure ℝ),∀ i : Ix4,
      DifferentiableAt ℝ (fun s=>(b (f s)) i) t := ae_all_iff.mpr Dcoord
  filter_upwards [Dall] with t D T
  have DT : DifferentiableAt ℝ (b∘f) t := (differentiableAt_piLp 2).2 D
  have EQ : b =ᶠ[𝓝 t] (b∘f) := by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with y Y
    exact congrArg b (E y (Ioo_subset_Icc_self Y)).symm
  exact DT.congr_of_eventuallyEq EQ

/-- The same native metric curve is supplied to the original rough
achronal-geodesic theorem. A strict local clock gives the required
non-repetition without replacing the parameter by a coordinate line. -/
theorem actualS1_native_chart_window_limit_is_same_rough_nonstationary_causal_trace
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (R a d : ℝ) (ad : a≤d) (b : ℝ→SpaceTimeModel) (K : NNReal)
    (B : LipschitzOnWith K b (Icc a d))
    (buffer : ∃ r<R,MapsTo b (Icc a d) (closedBall z r))
    (causal : ∀ t∈Ioo a d,DifferentiableAt ℝ b t→ChartCausal G V (b t) (deriv b t))
    (ell : SpaceTimeModel→L[ℝ]ℝ) (m : ℝ) (m0 : 0<m)
    (pace : ∀ t∈Ioo a d,m*(t-a)≤ell (b t-b a)) :
    ChartLipschitzCausalTrace G V z R b a d ∧ ∀ t∈Ioo a d,b a≠b t := by
  refine ⟨⟨⟨K,B⟩,buffer,?_⟩,?_⟩
  · filter_upwards [actualS1_native_ae_derivative_from_same_closed_window b a d ad K B] with t D T
    exact ⟨deriv b t,(D T).hasDerivAt,causal t T (D T)⟩
  · intro t T E
    have H := pace t T
    rw [←E,sub_self,map_zero] at H
    exact (not_le_of_gt (mul_pos m0 (sub_pos.mpr T.1))) H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_ae_derivative_from_same_closed_window
#print axioms EMClassification.Tod4.actualS1_native_chart_window_limit_is_same_rough_nonstationary_causal_trace
