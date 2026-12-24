import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Original C30R L4960–4978. A real positive integrating factor on
the distinguished cylindrical ray. The comparison costs depend on the
ray's L¹ field error, not the support of any spinor correction. -/
namespace EMClassification.Tod3.SpinEnd

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def spinRayIntegratingFactor (s₀ : ℝ) (electric : ℝ→ℝ) (s : ℝ) : ℝ :=
  Real.exp ((∫ l in s₀..s,electric l)/2)

theorem positive_spin_ray_factor (s₀ : ℝ) (electric : ℝ→ℝ) (s : ℝ) :
    0<spinRayIntegratingFactor s₀ electric s := Real.exp_pos _

theorem spin_ray_factor_derivative (s₀ : ℝ) {electric : ℝ→ℝ} (ec : Continuous electric) (s : ℝ) :
    HasDerivAt (spinRayIntegratingFactor s₀ electric)
      ((electric s/2)*spinRayIntegratingFactor s₀ electric s) s := by
  have d := intervalIntegral.integral_hasDerivAt_right (ec.intervalIntegrable s₀ s)
    (ec.stronglyMeasurableAtFilter volume (𝓝 s)) ec.continuousAt
  have q := d.div_const 2
  have e := (Real.hasDerivAt_exp ((∫ l in s₀..s,electric l)/2)).comp s q
  rw [mul_comm]
  exact e

theorem spin_ray_factor_bounds {s₀ M : ℝ} {electric : ℝ→ℝ}
    (ec : Continuous electric)
    (iv : IntegrableOn (fun s => electric s-1) (Ici s₀))
    (bill : (∫ s in Ici s₀,|electric s-1|)≤M) {s : ℝ} (sp : s₀≤s) :
    Real.exp ((s-s₀-M)/2)≤spinRayIntegratingFactor s₀ electric s ∧
      spinRayIntegratingFactor s₀ electric s≤Real.exp ((s-s₀+M)/2) := by
  let g : ℝ→ℝ := fun t => electric t-1
  have gInt : IntervalIntegrable g volume s₀ s := (ec.sub continuous_const).intervalIntegrable s₀ s
  have eq : (∫ t in s₀..s,electric t)=(s-s₀)+(∫ t in s₀..s,g t) := by
    have h : (∫ t in s₀..s,(1:ℝ)+g t)=
        (∫ _ in s₀..s,(1:ℝ))+(∫ t in s₀..s,g t) :=
      intervalIntegral.integral_add (intervalIntegrable_const) gInt
    have e : (fun t : ℝ => 1+g t)=electric := by
      funext t
      dsimp [g]
      ring
    simpa [e] using h
  have budget : |∫ t in s₀..s,g t|≤M := by
    rw [intervalIntegral.integral_of_le sp,←Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in Ioc s₀ s,‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ici s₀,‖g t‖ := setIntegral_mono_set iv.norm
        (Eventually.of_forall fun t => norm_nonneg _)
        (Eventually.of_forall fun _ hs => hs.1.le)
      _ ≤ M := by simpa [g,Real.norm_eq_abs] using bill
  have gL := abs_le.mp budget
  unfold spinRayIntegratingFactor
  rw [eq]
  exact ⟨Real.exp_le_exp.mpr (by linarith [gL.1]),Real.exp_le_exp.mpr (by linarith [gL.2])⟩

theorem spin_ray_factor_inverse_square_tail {s₀ M : ℝ} {electric : ℝ→ℝ}
    (ec : Continuous electric)
    (iv : IntegrableOn (fun s => electric s-1) (Ici s₀))
    (bill : (∫ s in Ici s₀,|electric s-1|)≤M) {s : ℝ} (sp : s₀≤s) :
    IntegrableOn (fun t => (spinRayIntegratingFactor s₀ electric t)⁻¹^2) (Ioi s) ∧
      (spinRayIntegratingFactor s₀ electric s)^2 *
        (∫ t in Ioi s, (spinRayIntegratingFactor s₀ electric t)⁻¹^2) ≤ Real.exp (2*M) := by
  let j := spinRayIntegratingFactor s₀ electric
  let B (t : ℝ) := Real.exp (s₀+M)*Real.exp (-t)
  have jc : Continuous j := continuous_iff_continuousAt.mpr fun s =>
    (spin_ray_factor_derivative s₀ ec s).continuousAt
  have bc : IntegrableOn B (Ioi s) := by
    have p := (integrableOn_exp_mul_Ioi (show (-1:ℝ)<0 by norm_num) s).const_mul (Real.exp (s₀+M))
    change Integrable B (volume.restrict (Ioi s))
    simpa only [B, neg_mul, one_mul] using p
  have pt (t : ℝ) (ht : t∈Ioi s) : (j t)⁻¹^2≤B t := by
    have h := (spin_ray_factor_bounds ec iv bill (sp.trans ht.le)).1
    have k : (j t)⁻¹ ≤ (Real.exp ((t-s₀-M)/2))⁻¹ :=
      (inv_le_inv₀ (positive_spin_ray_factor s₀ electric t) (Real.exp_pos _)).2 h
    calc
      _ ≤ (Real.exp ((t-s₀-M)/2))⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (positive_spin_ray_factor s₀ electric t))) k _
      _ = _ := by
        change (Real.exp ((t-s₀-M)/2))⁻¹^2 = Real.exp (s₀+M)*Real.exp (-t)
        rw [←Real.exp_neg,pow_two,←Real.exp_add,←Real.exp_add]
        congr 1
        ring
  have ae : ∀ᵐ t ∂volume.restrict (Ioi s), (j t)⁻¹^2≤B t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall pt)
  have hc : Continuous (fun t => (j t)⁻¹^2) :=
    (jc.inv₀ (fun t => (positive_spin_ray_factor s₀ electric t).ne')).pow _
  have in2 : IntegrableOn (fun t => (j t)⁻¹^2) (Ioi s) :=
    bc.mono' hc.aestronglyMeasurable (ae.mono fun t h => by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((j t)⁻¹))] using h)
  refine ⟨in2,?_⟩
  have t0 : 0≤∫ t in Ioi s, (j t)⁻¹^2 := integral_nonneg fun _ => sq_nonneg _
  have v := integral_mono_ae in2 bc ae
  have up := (spin_ray_factor_bounds ec iv bill sp).2
  have mass : (∫ t in Ioi s,B t)=Real.exp (s₀+M-s) := by
    unfold B
    rw [integral_const_mul]
    have e : (∫ t in Ioi s,Real.exp (-t))=Real.exp (-s) := by
      simpa using (integral_exp_mul_Ioi (show (-1:ℝ)<0 by norm_num) s :
        (∫ t in Ioi s,Real.exp ((-1:ℝ)*t))= -Real.exp ((-1:ℝ)*s)/(-1:ℝ))
    rw [e,←Real.exp_add,sub_eq_add_neg]
  rw [mass] at v
  change j s ^2 * (∫ t in Ioi s, (j t)⁻¹^2)≤_
  calc
    _ ≤ (Real.exp ((s-s₀+M)/2))^2*Real.exp (s₀+M-s) :=
      mul_le_mul (pow_le_pow_left₀ (le_of_lt (positive_spin_ray_factor s₀ electric s)) up _) v
        t0 (sq_nonneg _)
    _ = _ := by rw [pow_two,←Real.exp_add,←Real.exp_add]; congr 1; ring

#print axioms spin_ray_factor_derivative
#print axioms spin_ray_factor_bounds
#print axioms spin_ray_factor_inverse_square_tail

end
end EMClassification.Tod3.SpinEnd

