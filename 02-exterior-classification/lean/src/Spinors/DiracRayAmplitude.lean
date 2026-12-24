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

/-- The derivative of the amplitude is the actual radial defect, not a
separately prescribed forcing function. -/
theorem spin_exact_radial_derivative (s₀ : ℝ) {electric v : ℝ→ℝ}
    (ec : Continuous electric) {x dx : ℝ} (d : HasDerivAt v dx x) :
    HasDerivAt (fun t => v t / spinRayIntegratingFactor s₀ electric t)
      ((2 * dx-v x*electric x)*(spinRayIntegratingFactor s₀ electric x)⁻¹/2) x := by
  have p := positive_spin_ray_factor s₀ electric x
  have m := d.div (spin_ray_factor_derivative s₀ ec x) p.ne'
  convert m using 1
  field_simp [p.ne']

/-- True endpoint equation and the manuscript's sharp constants.
The limit need not be assumed; the natural growing and compact values
can be read by uniqueness of `Tendsto` in the caller. -/
theorem spin_radial_amplitude_from_tail {s₀ M s : ℝ} {electric v dv : ℝ→ℝ}
    (ec : Continuous electric)
    (ev : IntegrableOn (fun t => electric t-1) (Ici s₀))
    (eb : (∫ t in Ici s₀, |electric t-1|) ≤ M)
    (hs : s₀ ≤ s)
    (dvC : Continuous dv) (dvv : ∀ x, HasDerivAt v (dv x) x)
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
  have vc : Continuous v := continuous_iff_continuousAt.mpr fun x => (dvv x).continuousAt
  have Rc : Continuous R := (continuous_const.mul dvC).sub (vc.mul ec)
  have Gc : Continuous G := Rc.mul Gic
  obtain ⟨I₂,I_toll⟩ := spin_ray_factor_inverse_square_tail ec ev eb hs
  obtain ⟨Gint, Gsq⟩ := weighted_cauchy_schwarz (μ:=volume.restrict (Ioi s))
    Rc.aestronglyMeasurable Gic.aestronglyMeasurable r₂ I₂
  have FTC (t : ℝ) : W t = W s + (∫ l in s..t,G l)/2 := by
    have T := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=W) (f':=fun l => G l/2) (a:=s) (b:=t)
      (fun x _ => spin_exact_radial_derivative s₀ ec (dvv x))
      ((Gc.div_const 2).intervalIntegrable s t)
    rw [intervalIntegral.integral_div] at T
    linarith only [T]
  have Lim : Tendsto W atTop (𝓝 (W s + (∫ l in Ioi s,G l)/2)) := by
    have h : Tendsto (fun t : ℝ => ∫ l in s..t,G l) atTop (𝓝 (∫ l in Ioi s,G l)) :=
      intervalIntegral_tendsto_integral_Ioi s Gint tendsto_id
    exact ((h.div_const 2).const_add (W s)).congr fun t => (FTC t).symm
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

theorem spin_radial_actual_limit_bound {s₀ M s L : ℝ} {electric v dv : ℝ→ℝ}
    (ec : Continuous electric) (ev : IntegrableOn (fun t => electric t-1) (Ici s₀))
    (eb : (∫ t in Ici s₀, |electric t-1|) ≤ M) (hs : s₀ ≤ s)
    (dvC : Continuous dv) (dvv : ∀ x, HasDerivAt v (dv x) x)
    (r₂ : IntegrableOn (fun t => (2*dv t-v t*electric t)^2) (Ioi s))
    (Llim : Tendsto (fun t => v t/spinRayIntegratingFactor s₀ electric t) atTop (𝓝 L)) :
    (v s-spinRayIntegratingFactor s₀ electric s * L)^2 ≤
      Real.exp (2*M)/4 * (∫ t in Ioi s,(2*dv t-v t*electric t)^2) := by
  obtain ⟨lim,ineq⟩ := spin_radial_amplitude_from_tail ec ev eb hs dvC dvv r₂
  exact tendsto_nhds_unique Llim lim ▸ ineq

#print axioms spin_exact_radial_derivative
#print axioms spin_radial_amplitude_from_tail
#print axioms spin_radial_actual_limit_bound

end
end EMClassification.Tod3.SpinEnd
