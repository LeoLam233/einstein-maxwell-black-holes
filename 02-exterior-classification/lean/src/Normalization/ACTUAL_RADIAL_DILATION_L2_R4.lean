import TOD2_NORM_CIRCLE_OSCILLATION_R2
import TOD2_NORM_ORIGINAL_TRUE_TRANSVERSE_RADIUS_R2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! C30R L520–523. True two-dimensional volume and the
time Cauchy inequality pay the radial homotopy with no
loss of an R weight. This keeps s=0 off the dilation
change of variables, where no inverse map exists. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 4130
set_option maxHeartbeats 2000000

theorem norm_actual_plane_squared_dilation (H : NormPlane→ℝ)
    (h : Integrable (fun x=>(H x)^2)) (s : ℝ) (hs : 0<s) :
    Integrable (fun x=>(s*H (s • x))^2) ∧
    (∫x,(s*H (s • x))^2)=∫x,(H x)^2 := by
  have F : (fun x:NormPlane=>(s*H (s • x))^2)=
      (fun x=>s^2*(H (s • x))^2) := funext (fun _=>mul_pow _ _ _)
  have dim : Module.finrank ℝ NormPlane=2 := by
    simp [NormPlane,Module.finrank_prod]
  refine ⟨F.symm ▸ (h.comp_smul hs.ne').const_mul (s^2),?_⟩
  have D := Measure.integral_comp_smul_of_nonneg
    (volume:Measure NormPlane) (fun x=>(H x)^2) s (hR:=hs.le)
  change (∫x:NormPlane,(H (s • x))^2)=_ at D
  rw [dim,smul_eq_mul] at D
  rw [F,integral_const_mul,D,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

theorem norm_actual_plane_radial_dilation_energy (H : NormPlane→ℝ) (cH : Continuous H)
    (h : Integrable (fun x=>(H x)^2)) :
    let G := fun x:NormPlane=>∫s in (0:ℝ)..1,s*H (s • x)
    Integrable (fun x=>(G x)^2) ∧
    (∫x,(G x)^2)≤∫x,(H x)^2 := by
  intro G
  let μ := (volume:Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let F := fun p:ℝ×NormPlane=>(p.1*H (p.1 • p.2))^2
  have cF : Continuous F := by
    unfold F
    fun_prop
  have sp (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      Integrable (fun x=>F (s,x)) ∧ (∫x,F (s,x))=∫x,(H x)^2 :=
    norm_actual_plane_squared_dilation H h s hs.1
  have J : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff cF.aestronglyMeasurable).2
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (fun s hs=>(sp s hs).1)),?_⟩
    refine (integrable_const (∫x,(H x)^2)).congr
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (fun s hs=>?_)))
    simpa only [F,Real.norm_eq_abs,abs_pow,sq_abs] using (sp s hs).2.symm
  have A : Integrable (fun x=>∫s,F (s,x) ∂μ) := J.integral_prod_right
  have energy (x : NormPlane) : (G x)^2≤∫s,F (s,x) ∂μ := by
    have cX : Continuous (fun s:ℝ=>s*H (s • x)) := by fun_prop
    have Q := original_circle_cauchy_square (fun s=>s*H (s • x)) 1 zero_lt_one cX.continuousOn
    simp only [one_mul,intervalIntegral.integral_of_le zero_le_one] at Q
    unfold G F μ
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact Q
  have Gm : AEStronglyMeasurable G (volume:Measure NormPlane) := by
    have c : Continuous (fun p:ℝ×NormPlane=>p.1*H (p.1 • p.2)) := by fun_prop
    have := c.stronglyMeasurable.integral_prod_left' (μ:=μ)
    change StronglyMeasurable (fun x:NormPlane=>∫s,s*H (s • x) ∂μ) at this
    have E : G=(fun x=>∫s,s*H (s • x) ∂μ) := funext (fun _=>intervalIntegral.integral_of_le zero_le_one)
    exact E.symm ▸ this.aestronglyMeasurable
  have IG : Integrable (fun x=>(G x)^2) :=
    A.mono' (Gm.pow 2) (Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using energy x)
  refine ⟨IG,(integral_mono IG A energy).trans_eq ?_⟩
  calc
    (∫x:NormPlane,∫s,F (s,x) ∂μ)=∫p,F p ∂(μ.prod volume) := (integral_prod_symm F J).symm
    _=(∫s,(∫x:NormPlane,F (s,x)) ∂μ) := integral_prod F J
    _=∫s,(∫x,(H x)^2) ∂μ :=
      integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall (fun s hs=>(sp s hs).2)))
    _=∫x,(H x)^2 := by
      rw [integral_const]
      simp [μ,measureReal_def]

end
end EMClassification
#print axioms EMClassification.norm_actual_plane_squared_dilation
#print axioms EMClassification.norm_actual_plane_radial_dilation_energy

