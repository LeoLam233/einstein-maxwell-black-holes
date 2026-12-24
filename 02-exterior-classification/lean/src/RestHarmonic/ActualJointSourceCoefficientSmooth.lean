import integration_tod3.RestActualJointBilinearPhysicalSource
import integration_tod3.RestActualFaradayCoefficientSmooth
import integration_tod3.RestActualSpatialJetBasis

/-! Smoothness of the actual PDE's quadratic coefficients.
Every term is a finite contraction of the actual inverse,
volume and the exact first-jet linear physical field. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev RestSmoothCoefficient (f : RestMetricMatrix→ℝ) : Prop :=
  ContDiffOn ℝ ∞ f restTimelikeCoefficientDomain

theorem restSmoothCoefficient_finiteSum {I : Type*} [Fintype I]
    (f : I→RestMetricMatrix→ℝ) (h : ∀ i,RestSmoothCoefficient (f i)) :
    RestSmoothCoefficient (fun G=>∑ i,f i G) := by
  classical
  have H (s : Finset I) : RestSmoothCoefficient (fun G=>∑ i∈s,f i G) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
    | @insert i s ih hS =>
      simp only [Finset.sum_insert ih]
      exact (h i).add hS
  exact H Finset.univ

theorem restCoefficient_Gamma (k a b : Ix4) (p : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restMetricUpperGammaLinear G k a b p) := by
  unfold restMetricUpperGammaLinear
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact restSmoothCoefficient_finiteSum _ (fun d=>(restTimelike_inverse_entry_smooth k d).mul contDiffOn_const)

theorem restCoefficient_inverseFirst (d a b : Ix4) (p : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restInverseFirstLinear G d a b p) := by
  unfold restInverseFirstLinear
  simp only [LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact (restSmoothCoefficient_finiteSum _ (fun j=>restSmoothCoefficient_finiteSum _ (fun k=>
    ((restTimelike_inverse_entry_smooth a j).mul (restTimelike_inverse_entry_smooth k b)).mul
      contDiffOn_const))).neg

theorem restCoefficient_raisedFaraday (s : ℝ) (a b : Ix4) (p : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restRaisedFaradayLinear G s a b p) := by
  unfold restRaisedFaradayLinear
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact restSmoothCoefficient_finiteSum _ (fun i=>restSmoothCoefficient_finiteSum _ (fun j=>
    ((restTimelike_inverse_entry_smooth a i).mul (restTimelike_inverse_entry_smooth b j)).mul
      (restCoefficient_FaradayEntry s i j p)))

theorem restCoefficient_magnetic (s : ℝ) (a b : Ix4) (p : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restMagneticFirstLinear G s a b p) := by
  unfold restMagneticFirstLinear
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hρ : RestSmoothCoefficient (fun G=>s*(Real.sqrt (-G.det)/2)) :=
    contDiffOn_const.mul (restTimelike_volume_smooth.div_const 2)
  exact hρ.mul (restSmoothCoefficient_finiteSum _ (fun i=>restSmoothCoefficient_finiteSum _
    (fun j=>contDiffOn_const.mul (restCoefficient_raisedFaraday s i j p))))

theorem restCoefficient_Ricci (a b : Ix4) (p q : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restBilinearRicciSource G a b p q) := by
  unfold restBilinearRicciSource
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,rest_product_first_jets_read]
  apply ContDiffOn.add
  · exact restSmoothCoefficient_finiteSum _ (fun j=>restSmoothCoefficient_finiteSum _ (fun k=>
      ((restCoefficient_inverseFirst j j k p).mul contDiffOn_const).sub
        ((restCoefficient_inverseFirst b j k p).mul contDiffOn_const)))
  · exact restSmoothCoefficient_finiteSum _ (fun j=>restSmoothCoefficient_finiteSum _ (fun k=>
      ((restCoefficient_Gamma j j k p).mul (restCoefficient_Gamma k a b q)).sub
        ((restCoefficient_Gamma j b k p).mul (restCoefficient_Gamma k a j q))))

theorem restCoefficient_harmonic (a b : Ix4) (p q : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restBilinearHarmonicSource G a b p q) := by
  unfold restBilinearHarmonicSource
  simp only [LinearMap.sum_apply,rest_product_first_jets_read]
  exact restSmoothCoefficient_finiteSum _ (fun j=>restSmoothCoefficient_finiteSum _ (fun k=>
    (restCoefficient_inverseFirst a j k p).mul contDiffOn_const))

theorem restCoefficient_stress (s : ℝ) (a b : Ix4) (p q : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restBilinearMaxwellStress G s a b p q) := by
  unfold restBilinearMaxwellStress
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    rest_product_first_jets_read]
  apply ContDiffOn.sub
  · exact restSmoothCoefficient_finiteSum _ (fun i=>restSmoothCoefficient_finiteSum _ (fun j=>
      (restTimelike_inverse_entry_smooth i j).mul
        ((restCoefficient_FaradayEntry s a i p).mul (restCoefficient_FaradayEntry s b j q))))
  · exact ((restMetric_entry_contDiff a b).contDiffOn.div_const 4).mul
      (restSmoothCoefficient_finiteSum _ (fun i=>restSmoothCoefficient_finiteSum _ (fun j=>
        (restCoefficient_FaradayEntry s i j p).mul (restCoefficient_raisedFaraday s i j q))))

theorem restCoefficient_IndeedEinstein (s : ℝ) (a b : Ix4) (p q : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restBilinearPhysicalEinstein G s a b p q) := by
  unfold restBilinearPhysicalEinstein
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  exact (((contDiffOn_const.mul (restCoefficient_Ricci a b p q)).sub
    (restCoefficient_harmonic a b p q)).sub (restCoefficient_harmonic b a p q)).sub
    (contDiffOn_const.mul (restCoefficient_stress s a b p q))

theorem restCoefficient_IndeedPotential (s : ℝ) (mag : Bool) (p q : RestJointFirstJet) :
    RestSmoothCoefficient (fun G=>restBilinearPhysicalPotential G s mag p q) := by
  unfold restBilinearPhysicalPotential
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,rest_product_first_jets_read]
  refine restSmoothCoefficient_finiteSum _ (fun a=>restSmoothCoefficient_finiteSum _
    (fun b=>restSmoothCoefficient_finiteSum _ (fun k=>
      (restTimelike_inverse_entry_smooth a b).mul ((restCoefficient_Gamma k a 0 p).mul ?_))))
  cases mag
  · exact restCoefficient_FaradayEntry s k b q
  · exact restCoefficient_magnetic s k b q

def restPhysicalNativeBilinear (G : RestMetricMatrix) (s : ℝ)
    (k : RestPhysicalComponent) : RestJetBilinear :=
  Sum.elim (fun ij=>restBilinearPhysicalEinstein G s ij.1 ij.2)
    (restBilinearPhysicalPotential G s) k

def restPhysicalNativeCoefficient (s : ℝ) (c : RestPhysicalComponent)
    (i j : RestSpatialJetIndex) (G : RestMetricMatrix) : ℝ :=
  restPhysicalNativeBilinear G s c (restSpatialJetUnit i) (restSpatialJetUnit j)

theorem rest_actual_all_native_sources_coefficients_smooth
    (s : ℝ) (c : RestPhysicalComponent) (i j : RestSpatialJetIndex) :
    RestSmoothCoefficient (restPhysicalNativeCoefficient s c i j) := by
  cases c with
  | inl ab => exact restCoefficient_IndeedEinstein s ab.1 ab.2 _ _
  | inr mag => exact restCoefficient_IndeedPotential s mag _ _

#print axioms restCoefficient_IndeedEinstein
#print axioms restCoefficient_IndeedPotential
#print axioms rest_actual_all_native_sources_coefficients_smooth
end
end EMClassification.Tod3.RestHarmonic