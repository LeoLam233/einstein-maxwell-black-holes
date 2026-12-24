import integration_tod3.RestActualTwistCriticalAssembly
import integration_tod3.RestActualPhysicalMonopoleRays
import integration_tod3.RestActualErnstSameMonopole

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

structure RestActualNormalizedTwistOnChart {V : Set SpaceTimeModel}
    (C : RestActualStationaryChart V) (τ : ℝ) where
  ψ : SpaceTimeModel→ℝ
  smooth : ContDiffOn ℝ ∞ ψ V
  sameDifferential : ∀ z∈V,∀ i : Ix3,chartPartial ψ z i.succ=
    restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation z i.succ
  normalized : ∀ n : SpaceModel,‖n‖=1→
    Tendsto (fun r : ℝ=>ψ (restTimeWrittenSlice τ (r • n))) atTop (𝓝 0)

theorem rest_actual_original_normalized_twist_on_full_far_end
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R,∃ K≥0,∀ x : SpaceModel,R≤‖x‖→
      |Q.ψ (restTimeWrittenSlice τ x)|≤K*restActualTwistRadialPrimitive ‖x‖ := by
  obtain ⟨R,R1,K,K0,H⟩ := rest_actual_same_end_corrected_twist_d_log L tail
  let T := max S R+1
  have R_T : R<T := by unfold T; linarith only [le_max_right S R]
  have S_T : S<T := by unfold T; linarith only [le_max_left S R]
  have T1 : 1≤T := R1.trans R_T.le
  refine ⟨T,3*K,by positivity,?_⟩
  intro x hx
  let r := ‖x‖
  have r0 : 0<r := zero_lt_one.trans_le (T1.trans hx)
  let n := r⁻¹ • x
  have n1 : ‖n‖=1 := by
    unfold n
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r0)]
    exact inv_mul_cancel₀ r0.ne'
  have Rn (t : ℝ) (ht : T≤t) : ‖t • n‖=t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (T1.trans ht)),n1,mul_one]
  have ST (t : ℝ) (ht : T≤t) : restTimeWrittenSlice τ (t • n)∈V :=
    tail _ (by rw [Rn t ht]; exact S_T.trans_le ht)
  have dψ (t : ℝ) (ht : T≤t) :
      DifferentiableAt ℝ Q.ψ (restTimeWrittenSlice τ (t • n)) :=
    ((Q.smooth _ (ST t ht)).contDiffAt (C.isOpen.mem_nhds (ST t ht))).differentiableAt (by simp)
  have Dψ (t : ℝ) (ht : T≤t) (i : Ix3) :
      |chartPartial Q.ψ (restTimeWrittenSlice τ (t • n)) i.succ|≤K*((1+Real.log t)/t^3) := by
    rw [Q.sameDifferential _ (ST t ht)]
    have E := H (t • n) (by rw [Rn t ht]; exact R_T.trans_le ht) i
    rwa [Rn t ht] at E
  have H := rest_actual_radial_line_from_same_written_twist Q.ψ τ n n1 T K T1 K0
    dψ Dψ (Q.normalized n n1) r hx
  have E : r • n=x := by
    unfold n
    rw [smul_smul,mul_inv_cancel₀ r0.ne',one_smul]
  rwa [E] at H

def RestActualStationaryChart.complexPotential
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (z : SpaceTimeModel) : ℂ :=
  (C.electric z:ℂ)+Complex.I*(C.magnetic z:ℂ)

def RestActualStationaryChart.ernst
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (ψ : SpaceTimeModel→ℝ)
    (z : SpaceTimeModel) : ℂ :=
  ((-C.metric z 0 0-(C.electric z)^2-(C.magnetic z)^2:ℝ):ℂ)+Complex.I*(ψ z:ℂ)

theorem rest_actual_same_physical_Ernst_and_Phi_monopoles
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r) :
    let μ (k : RestPhysicalComponent) := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ k))
    let z := fun r=>restTimeWrittenSlice τ (x r)
    Tendsto (fun r : ℝ=>(r:ℂ)*(C.ernst Q.ψ (z r)-1)) atTop (𝓝 (-(μ (.inl (0,0)):ℂ))) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*C.complexPotential (z r)) atTop
      (𝓝 ((μ (.inr false):ℂ)+Complex.I*(μ (.inr true):ℂ))) := by
  let μ (k : RestPhysicalComponent) := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ k))
  let z := fun r=>restTimeWrittenSlice τ (x r)
  have H := (rest_actual_original_critical_read_on_any_moving_sphere L (.inl (0,0)) x radius).1.neg
  have H0 : Tendsto (fun r=>r*((-C.metric (z r) 0 0)-1)) atTop (𝓝 (-μ (.inl (0,0)))) := by
    apply H.congr
    intro r
    change -(r*(C.metric (z r) 0 0-originalRestFlatMetric 0 0))=_
    norm_num [originalRestFlatMetric,Matrix.diagonal_apply]
    ring
  have U := (rest_actual_original_critical_read_on_any_moving_sphere L (.inr false) x radius).1
  have W := (rest_actual_original_critical_read_on_any_moving_sphere L (.inr true) x radius).1
  obtain ⟨R,K,_K0,P⟩ := rest_actual_original_normalized_twist_on_full_far_end L Q tail
  have ψ : Tendsto (fun r : ℝ=>r*Q.ψ (z r)) atTop (𝓝 0) := by
    apply rest_actual_radius_times_normalized_twist_zero _ K
    filter_upwards [radius,eventually_ge_atTop R] with r hr hR
    have E := P (x r) (hr.symm▸hR)
    rwa [hr] at E
  exact rest_actual_true_Ernst_monopole_from_same_component_limits
    (fun r=> -C.metric (z r) 0 0) (fun r=>C.electric (z r)) (fun r=>C.magnetic (z r))
    (fun r=>Q.ψ (z r)) (μ (.inl (0,0))) (μ (.inr false)) (μ (.inr true)) H0 U W ψ

#print axioms rest_actual_original_normalized_twist_on_full_far_end
#print axioms rest_actual_same_physical_Ernst_and_Phi_monopoles
end
end EMClassification.Tod3.RestHarmonic