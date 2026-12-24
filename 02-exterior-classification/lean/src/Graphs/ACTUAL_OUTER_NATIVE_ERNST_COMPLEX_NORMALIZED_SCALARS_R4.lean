import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ERNST_SCALED_FACTORS_SAME_FIELDS_R2
import integration_tod3.PairedFluxActualSameUnitErnstPRatioFirst
import integration_tod3.StationaryActualAuxiliaryMaxwellRead

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux
noncomputable section

abbrev ActualOuterErnstAnnularComplexData := (ℂ × ℂ) × ℝ

/-- Pole-free real parameters for C30R's P₂/R, b/R and C on the
fixed annulus. The reciprocal acts on R U, not on the small U. -/
def actualOuterAnnularErnstScalars (v : ActualOuterErnstAnnularComplexData) : ActualOuterErnstAnnularData :=
  let P := (v.1.1)⁻¹-(v.2:ℂ)
  let C := v.1.2/v.1.1
  (((P.re,-P.im),(C.re,C.im)),v.2)

theorem actualOuter_ernst_annular_complex_parameter_is_same_physical_reciprocal
    (E Φ : SpaceModel→ℂ) (x : SpaceModel) (R : ℝ) (R0 : R≠0)
    (U0 : actualWeakErnstU E x≠0) :
    let P := actualWeakErnstP E x
    let C := actualWeakErnstC E Φ x
    actualOuterAnnularErnstScalars
      (((R:ℂ)*actualWeakErnstU E x,(R:ℂ)*Φ x),R⁻¹)=
      (((P.re/R,-P.im/R),(C.re,C.im)),R⁻¹) := by
  intro P C
  have r0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr R0
  have eP : ((R:ℂ)*actualWeakErnstU E x)⁻¹-((R⁻¹:ℝ):ℂ)=P*((R⁻¹:ℝ):ℂ) := by
    dsimp only [P,actualWeakErnstP]
    rw [mul_inv_rev,Complex.ofReal_inv,sub_mul,one_mul]
  have eC : (R:ℂ)*Φ x/((R:ℂ)*actualWeakErnstU E x)=C := by
    dsimp only [C,actualWeakErnstC]
    field_simp [r0,U0]
  simp only [actualOuterAnnularErnstScalars,eP,eC,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add,div_eq_mul_inv,neg_mul]

theorem actualOuter_annular_complex_inverse_is_true_real_smooth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : V→ℂ) (x : V) (n : ℕ∞ω) (C : ContDiffAt ℝ n χ x) (h0 : χ x≠0) :
    ContDiffAt ℝ n (fun y=>(χ y)⁻¹) x := by
  have re : ContDiffAt ℝ n (fun y=>(χ y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x C
  have im : ContDiffAt ℝ n (fun y=>(χ y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x C
  have N : ContDiffAt ℝ n (fun y=>Complex.normSq (χ y)) x := by
    simp only [Complex.normSq_apply]
    exact (re.mul re).add (im.mul im)
  have invN := N.inv (Complex.normSq_pos.mpr h0).ne'
  have co : ContDiffAt ℝ n (fun y=>(((Complex.normSq (χ y))⁻¹ : ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x invN
  have bar : ContDiffAt ℝ n (fun y=>star (χ y)) x :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.contDiffAt.comp x C
  have eq : (fun y=>(χ y)⁻¹)=ᶠ[𝓝 x] (fun y=>star (χ y)*(((Complex.normSq (χ y))⁻¹ : ℝ):ℂ)) := by
    filter_upwards [C.continuousAt.eventually (isOpen_compl_singleton.mem_nhds h0)] with y hy
    rw [Complex.ofReal_inv]
    have hb : star (χ y)≠0 := star_ne_zero.mpr hy
    have hd : (Complex.normSq (χ y):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hy).ne'
    field_simp [hy,hd,hb]
    rw [EMClassification.Tod3.StationaryTransform.actual_normSq_real_denominator,
      mul_div_assoc,div_self hy,mul_one]
  exact (bar.mul co).congr_of_eventuallyEq eq

theorem actualOuter_actual_ernst_annular_scalars_smooth_on_true_reciprocal_room :
    let O := {v : ActualOuterErnstAnnularComplexData | v.1.1≠0}
    IsOpen O ∧ ContDiffOn ℝ ∞ actualOuterAnnularErnstScalars O := by
  intro O
  let U := fun v : ActualOuterErnstAnnularComplexData=>v.1.1
  let Φ := fun v : ActualOuterErnstAnnularComplexData=>v.1.2
  let e := fun v : ActualOuterErnstAnnularComplexData=>v.2
  have Uc : ContDiff ℝ ∞ U := contDiff_fst.comp contDiff_fst
  have Φc : ContDiff ℝ ∞ Φ := contDiff_snd.comp contDiff_fst
  have ec : ContDiff ℝ ∞ e := contDiff_snd
  have Oo : IsOpen O := isOpen_compl_singleton.preimage Uc.continuous
  refine ⟨Oo,?_⟩
  intro x X
  have Ui := actualOuter_annular_complex_inverse_is_true_real_smooth U x ∞ Uc.contDiffAt X
  have P : ContDiffAt ℝ ∞ (fun y=> (U y)⁻¹-(e y:ℂ)) x :=
    Ui.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp x ec.contDiffAt)
  have C : ContDiffAt ℝ ∞ (fun y=>Φ y/U y) x := by
    simp only [div_eq_mul_inv]
    exact Φc.contDiffAt.mul Ui
  have p := Complex.reCLM.contDiff.contDiffAt.comp x P
  have b := Complex.imCLM.contDiff.contDiffAt.comp x P
  have c := Complex.reCLM.contDiff.contDiffAt.comp x C
  have d := Complex.imCLM.contDiff.contDiffAt.comp x C
  exact (((p.prodMk b.neg).prodMk (c.prodMk d)).prodMk ec.contDiffAt).contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_ernst_annular_complex_parameter_is_same_physical_reciprocal
#print axioms EMClassification.Tod4.actualOuter_annular_complex_inverse_is_true_real_smooth
#print axioms EMClassification.Tod4.actualOuter_actual_ernst_annular_scalars_smooth_on_true_reciprocal_room
