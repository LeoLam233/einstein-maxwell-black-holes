import integration_tod3.RestActualJointFirstJetLinear
import integration_tod3.RestActualJointDoubledSources

/-! The actual native lower-order Einstein and two Maxwell
sources are bilinear in the same array of written first jets
with the zeroth-order physical metric fixed. The pointwise
identities used below are all produced from the original
metric, connection and two real potentials. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restBilinearRicciSource (G : Matrix Ix4 Ix4 ℝ) (i j : Ix4) : RestJetBilinear :=
  (∑ a : Ix4,∑ k : Ix4,
    (restProductFirstJets (restInverseFirstLinear G a a k) (restMetricLowerGammaLinear k i j)-
      restProductFirstJets (restInverseFirstLinear G j a k) (restMetricLowerGammaLinear k i a)))+
  ∑ a : Ix4,∑ k : Ix4,
    (restProductFirstJets (restMetricUpperGammaLinear G a a k) (restMetricUpperGammaLinear G k i j)-
      restProductFirstJets (restMetricUpperGammaLinear G a j k) (restMetricUpperGammaLinear G k i a))

def restBilinearHarmonicSource (G : Matrix Ix4 Ix4 ℝ) (i j : Ix4) : RestJetBilinear :=
  ∑ a : Ix4,∑ k : Ix4,
    restProductFirstJets (restInverseFirstLinear G i a k) (restMetricLowerGammaLinear j a k)

def restBilinearMaxwellStress (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (i j : Ix4) : RestJetBilinear :=
  (∑ a : Ix4,∑ b : Ix4,((G⁻¹) a b) •
    restProductFirstJets (restFaradayFirstLinear G s i a) (restFaradayFirstLinear G s j b))-
  (G i j/4) • ∑ a : Ix4,∑ b : Ix4,
    restProductFirstJets (restFaradayFirstLinear G s a b) (restRaisedFaradayLinear G s a b)

def restBilinearPhysicalEinstein (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (i j : Ix4) : RestJetBilinear :=
  (2:ℝ) • restBilinearRicciSource G i j-restBilinearHarmonicSource G i j-
    restBilinearHarmonicSource G j i-(4:ℝ) • restBilinearMaxwellStress G s i j

def restBilinearPhysicalPotential (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (mag : Bool) : RestJetBilinear :=
  ∑ a : Ix4,∑ b : Ix4,∑ k : Ix4,((G⁻¹) a b) •
    restProductFirstJets (restMetricUpperGammaLinear G k a 0)
      (if mag then restMagneticFirstLinear G s k b else restFaradayFirstLinear G s k b)

theorem rest_ricci_bilinear_reads_physical_source
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Ix4)
    (G : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hI : IsUnit (g x).det) :
    let P := restJointActualFirstJet g u v x
    restBilinearRicciSource (g x) i j P P=restWrittenNonprincipalRicci g x i j := by
  dsimp only
  unfold restBilinearRicciSource restWrittenNonprincipalRicci
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,rest_product_first_jets_read,
    rest_actual_inverse_first_linear_read g u v x _ _ _ G hI,rest_actual_lower_Gamma_linear_read,
    rest_actual_upper_Gamma_linear_read]

theorem rest_harmonic_bilinear_reads_physical_source
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Ix4)
    (G : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hI : IsUnit (g x).det) :
    let P := restJointActualFirstJet g u v x
    restBilinearHarmonicSource (g x) i j P P=restWrittenHarmonicProduct g x i j := by
  dsimp only
  unfold restBilinearHarmonicSource restWrittenHarmonicProduct restHarmonicContract
  simp only [LinearMap.sum_apply,rest_product_first_jets_read,
    rest_actual_inverse_first_linear_read g u v x _ _ _ G hI,rest_actual_lower_Gamma_linear_read]

theorem rest_stress_bilinear_reads_physical_source
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (s : ℝ) (i j : Ix4)
    (hL : ∀ a b,restFaradayFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=F x a b) :
    let P := restJointActualFirstJet g u v x
    restBilinearMaxwellStress (g x) s i j P P=emStress g F x i j := by
  dsimp only
  unfold restBilinearMaxwellStress emStress
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    rest_product_first_jets_read,hL,rest_actual_raised_Faraday_first_linear_read g F u v x s hL]
  congr 1
  refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>?_ ))
  ring

theorem rest_bilinear_charge_Einstein_reads_physical_source
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (s : ℝ) (i j : Ix4)
    (G : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) x) (hI : IsUnit (g x).det)
    (hL : ∀ a b,restFaradayFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=F x a b) :
    let P := restJointActualFirstJet g u v x
    restBilinearPhysicalEinstein (g x) s i j P P=
      2*restWrittenNonprincipalRicci g x i j-
      restWrittenHarmonicProduct g x i j-restWrittenHarmonicProduct g x j i-4*emStress g F x i j := by
  dsimp only
  unfold restBilinearPhysicalEinstein
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    rest_ricci_bilinear_reads_physical_source g u v x i j G hI,
    rest_harmonic_bilinear_reads_physical_source g u v x i j G hI,
    rest_harmonic_bilinear_reads_physical_source g u v x j i G hI,
    rest_stress_bilinear_reads_physical_source g F u v x s i j hL]

theorem rest_bilinear_potential_reads_same_physical_source
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (s : ℝ) (mag : Bool)
    (hL : ∀ a b,restFaradayFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=F x a b) :
    let P := restJointActualFirstJet g u v x
    let B := if mag then restWrittenSignedDual s g F else F
    restBilinearPhysicalPotential (g x) s mag P P=restWrittenPotentialSource g B x := by
  dsimp only
  unfold restBilinearPhysicalPotential restWrittenPotentialSource
  cases mag <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,rest_product_first_jets_read,hL,rest_actual_upper_Gamma_linear_read,
      rest_actual_magnetic_first_linear_read g F u v x s hL] <;>
    refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun k _=>?_ ))) <;>
    simp only [restWrittenMetricInv,mul_assoc]

#print axioms rest_bilinear_charge_Einstein_reads_physical_source
#print axioms rest_bilinear_potential_reads_same_physical_source
end
end EMClassification.Tod3.RestHarmonic
