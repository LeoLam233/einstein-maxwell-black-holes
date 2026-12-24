import integration_tod3.SpinDiracRayAmplitude
import integration_tod3.SpinDiracRayFactor
import integration_tod3.SpinDiracCS
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp

/-! C30R L4960–4979: exact ordinary improper integration of the
physical radial error, and the support-independent pointwise-to-tail
bound along each cylindrical ray. -/
namespace EMClassification.Tod3.SpinEnd

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- True endpoint equation and the manuscript's sharp constants.
The limit need not be assumed; the natural growing and compact values
can be read by uniqueness of `Tendsto` in the caller. -/
theorem actual_radial_amplitude_on_one_true_tail {s₀ M s : ℝ} {electric v dv : ℝ→ℝ}
    (ec : Continuous electric)
    (ev : IntegrableOn (fun t => electric t-1) (Ici s₀))
    (eb : (∫ t in Ici s₀, |electric t-1|) ≤ M)
    (hs : s₀ ≤ s)
    (dvC : ContinuousOn dv (Ici s₀)) (dvv : ∀ x∈Ici s₀,HasDerivAt v (dv x) x)
    (r₂ : IntegrableOn (fun t => (2*dv t-v t*electric t)^2) (Ioi s)) :
    let I := spinRayIntegratingFactor s₀ electric
    let R := fun t => 2*dv t-v t*electric t
    let amplitude := v s / I s + (∫ t in Ioi s, R t*(I t)⁻¹)/2
    Tendsto (fun t => v t/I t) atTop (𝓝 amplitude) ∧
       (v s-I s*amplitude)^2 ≤ Real.exp (2*M)/4 * (∫ t in Ioi s,R t^2) := by
  dsimp only
  let I := spinRayIntegratingFactor s₀ electric
  let R := fun t => 2*dv t-v t*electric t
  let G := fun t => R t*(I t)⁻¹
  let W := fun t => v t/I t
  have Ic : Continuous I := continuous_iff_continuousAt.mpr fun x =>
    (spin_ray_factor_derivative s₀ ec x).continuousAt
  have Gic : Continuous (fun t => (I t)⁻¹) := Ic.inv₀ fun t =>
    (positive_spin_ray_factor s₀ electric t).ne'
  have vc : ContinuousOn v (Ici s₀) := fun x hx=>(dvv x hx).continuousAt.continuousWithinAt
  have Rc : ContinuousOn R (Ici s₀) := (continuousOn_const.mul dvC).sub (vc.mul ec.continuousOn)
  have Gc : ContinuousOn G (Ici s₀) := Rc.mul Gic.continuousOn
  have subset : Ioi s⊆Ici s₀ := fun t ht=>hs.trans (mem_Ioi.mp ht).le
  obtain ⟨I₂,I_toll⟩ := spin_ray_factor_inverse_square_tail ec ev eb hs
  obtain ⟨Gint, Gsq⟩ := weighted_cauchy_schwarz (μ:=volume.restrict (Ioi s))
    ((Rc.mono subset).aestronglyMeasurable measurableSet_Ioi) Gic.aestronglyMeasurable r₂ I₂
  have FTC (t : ℝ) (ht : s≤t) : W t = W s + (∫ l in s..t,G l)/2 := by
    have sub : uIcc s t⊆Ici s₀ := by
      rw [uIcc_of_le ht]
      exact fun x hx=>hs.trans hx.1
    have Ci := (((Gc.div_const 2).mono sub).intervalIntegrable (μ:=volume))
    have T := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=W) (f':=fun l => G l/2) (a:=s) (b:=t)
      (fun x hx => spin_exact_radial_derivative s₀ ec (dvv x (sub hx))) Ci
    rw [intervalIntegral.integral_div] at T
    linarith only [T]
  have Lim : Tendsto W atTop (𝓝 (W s + (∫ l in Ioi s,G l)/2)) := by
    have h : Tendsto (fun t : ℝ => ∫ l in s..t,G l) atTop (𝓝 (∫ l in Ioi s,G l)) :=
      intervalIntegral_tendsto_integral_Ioi s Gint tendsto_id
    apply ((h.div_const 2).const_add (W s)).congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (FTC t ht).symm
  refine ⟨Lim,?_⟩
  change (v s-I s*(W s+(∫ t in Ioi s,G t)/2))^2 ≤
    Real.exp (2*M)/4 * (∫ t in Ioi s,R t^2)
  have bs : v s=I s*W s := by
    dsimp [W]
    rw [←mul_div_assoc, mul_comm (I s), mul_div_cancel_right₀ _ (positive_spin_ray_factor s₀ electric s).ne']
  have identity : (v s - I s*(W s+(∫ t in Ioi s,G t)/2))^2 =
      (I s)^2/4 * (∫ t in Ioi s,G t)^2 := by rw [bs]; ring
  have rn : 0 ≤ ∫ t in Ioi s,R t^2 := integral_nonneg fun t => sq_nonneg _
  rw [identity]
  calc
    _ ≤ (I s)^2/4 * ((∫ t in Ioi s,R t^2)*(∫ t in Ioi s,(I t)⁻¹^2)) :=
      mul_le_mul_of_nonneg_left Gsq (div_nonneg (sq_nonneg _) (by norm_num))
    _ = ((I s)^2 * (∫ t in Ioi s,(I t)⁻¹^2))/4 * (∫ t in Ioi s,R t^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right I_toll (by norm_num)) rn

theorem actual_radial_limit_bound_on_one_true_tail {s₀ M s L : ℝ} {electric v dv : ℝ→ℝ}
    (ec : Continuous electric) (ev : IntegrableOn (fun t => electric t-1) (Ici s₀))
    (eb : (∫ t in Ici s₀, |electric t-1|) ≤ M) (hs : s₀ ≤ s)
    (dvC : ContinuousOn dv (Ici s₀)) (dvv : ∀ x∈Ici s₀,HasDerivAt v (dv x) x)
    (r₂ : IntegrableOn (fun t => (2*dv t-v t*electric t)^2) (Ioi s))
    (Llim : Tendsto (fun t => v t/spinRayIntegratingFactor s₀ electric t) atTop (𝓝 L)) :
    (v s-spinRayIntegratingFactor s₀ electric s * L)^2 ≤
      Real.exp (2*M)/4 * (∫ t in Ioi s,(2*dv t-v t*electric t)^2) := by
  obtain ⟨lim,ineq⟩ := actual_radial_amplitude_on_one_true_tail ec ev eb hs dvC dvv r₂
  exact tendsto_nhds_unique Llim lim ▸ ineq

#print axioms actual_radial_amplitude_on_one_true_tail
#print axioms actual_radial_limit_bound_on_one_true_tail

end
end EMClassification.Tod3.SpinEnd
