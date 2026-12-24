import integration_tod3.RestActualFaradayLinearCoefficients
import integration_tod3.RestActualHarmonicQuadraticSource

/-! Actual rest-frame first-jet linear maps. Every first-order
factor in the physical nonlinear equations is a linear map of
the same three physical fields' written first differentials
once the zeroth-order Lorentz metric is fixed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

abbrev RestJointFirstJet := (Ix4→Ix4→Ix4→ℝ) × RestMaxwellGradientPair
abbrev RestJetRealLinear := RestJointFirstJet→ₗ[ℝ]ℝ
abbrev RestJetBilinear := RestJointFirstJet→ₗ[ℝ]RestJetRealLinear

def restJointActualFirstJet (g : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) :
    RestJointFirstJet :=
  (restWrittenMetricFirst g x,((fun a=>chartPartial u x a.succ),(fun a=>chartPartial v x a.succ)))

def restMetricFirstLinear (d a b : Ix4) : RestJetRealLinear where
  toFun p := p.1 d a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restMetricLowerGammaLinear (k a b : Ix4) : RestJetRealLinear :=
  (1/2:ℝ) • (restMetricFirstLinear a k b+restMetricFirstLinear b k a-restMetricFirstLinear k a b)

def restMetricUpperGammaLinear (G : Matrix Ix4 Ix4 ℝ) (k a b : Ix4) : RestJetRealLinear :=
  ∑ d : Ix4,(G⁻¹) k d • restMetricLowerGammaLinear d a b

def restInverseFirstLinear (G : Matrix Ix4 Ix4 ℝ) (d a b : Ix4) : RestJetRealLinear :=
  -∑ j : Ix4,∑ k : Ix4,((G⁻¹) a j*(G⁻¹) k b) • restMetricFirstLinear d j k

def restMatrixEntryLinear (i j : Ix4) : Matrix Ix4 Ix4 ℝ→ₗ[ℝ]ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restFaradayFirstLinear (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (a b : Ix4) : RestJetRealLinear :=
  (restMatrixEntryLinear a b).comp ((restPhysicalRecoveredFaradayLinear G s).comp
    (LinearMap.snd ℝ (Ix4→Ix4→Ix4→ℝ) RestMaxwellGradientPair))

def restRaisedFaradayLinear (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (a b : Ix4) : RestJetRealLinear :=
  ∑ i : Ix4,∑ j : Ix4,((G⁻¹) a i*(G⁻¹) b j) • restFaradayFirstLinear G s i j

def restMagneticFirstLinear (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (i j : Ix4) : RestJetRealLinear :=
  (s*(Real.sqrt (-G.det)/2)) • ∑ a : Ix4,∑ b : Ix4,
    leviCivita i j a b • restRaisedFaradayLinear G s a b

def restProductFirstJets (a b : RestJetRealLinear) : RestJetBilinear where
  toFun p := a p • b
  map_add' p q := by simp only [map_add,add_smul]
  map_smul' t p := by simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_smul]

theorem rest_product_first_jets_read (a b : RestJetRealLinear) (p q : RestJointFirstJet) :
    restProductFirstJets a b p q=a p*b q := rfl

theorem rest_actual_lower_Gamma_linear_read
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (k a b : Ix4) :
    restMetricLowerGammaLinear k a b (restJointActualFirstJet g u v x)=
      restWrittenLowerGamma g x k a b := rfl

theorem rest_actual_upper_Gamma_linear_read
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (k a b : Ix4) :
    restMetricUpperGammaLinear (g x) k a b (restJointActualFirstJet g u v x)=
      christoffel g x k a b := by
  unfold restMetricUpperGammaLinear
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,rest_actual_lower_Gamma_linear_read]
  exact (rest_actual_raised_Gamma g x k a b).symm

theorem rest_actual_inverse_first_linear_read
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d a b : Ix4)
    (G : ∀ i j,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (hI : IsUnit (g x).det) :
    restInverseFirstLinear (g x) d a b (restJointActualFirstJet g u v x)=
      restWrittenInverseFirst g x d a b := by
  unfold restInverseFirstLinear
  simp only [LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [rest_actual_first_inverse_algebra g x d a b G hI]
  congr 1
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _=>Finset.sum_congr rfl (fun j _=>?_ ))
  change (((g x)⁻¹) a j*((g x)⁻¹) k b)*restWrittenMetricFirst g x d j k=
    (((g x)⁻¹) a j*restWrittenMetricFirst g x d j k)*((g x)⁻¹) k b
  ring

theorem rest_actual_Faraday_first_linear_read
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (s : ℝ)
    (hs : s=1 ∨ s= -1) (hd : (g x).det<0) (hT : g x 0 0<0)
    (hg : (g x).transpose=g x)
    (hF : ∀ i j,F x i j= -F x j i)
    (hE : ∀ i : Ix3,chartPartial u x i.succ=F x 0 i.succ)
    (hM : ∀ i : Ix3,chartPartial v x i.succ=s*hodgeTwo g F x 0 i.succ)
    (a b : Ix4) :
    restFaradayFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=F x a b := by
  have H := rest_actual_Faraday_is_same_linear_jet g F x s _ _ hs hd hT hg hF hE hM
  exact (congrArg (fun Z : Matrix Ix4 Ix4 ℝ=>Z a b) H).symm

theorem rest_actual_raised_Faraday_first_linear_read
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (s : ℝ)
    (hL : ∀ a b,restFaradayFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=F x a b)
    (a b : Ix4) :
    restRaisedFaradayLinear (g x) s a b (restJointActualFirstJet g u v x)=raiseTwo g F x a b := by
  unfold restRaisedFaradayLinear raiseTwo
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hL]

theorem rest_actual_magnetic_first_linear_read
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (s : ℝ)
    (hL : ∀ a b,restFaradayFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=F x a b)
    (a b : Ix4) :
    restMagneticFirstLinear (g x) s a b (restJointActualFirstJet g u v x)=
      restWrittenSignedDual s g F x a b := by
  unfold restMagneticFirstLinear restWrittenSignedDual
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,Matrix.smul_apply,
    rest_actual_raised_Faraday_first_linear_read g F u v x s hL]
  change _=s*((Real.sqrt (-(g x).det)/2)*∑ i : Ix4,∑ j : Ix4,leviCivita a b i j*raiseTwo g F x i j)
  ring

#print axioms rest_actual_inverse_first_linear_read
#print axioms rest_actual_Faraday_first_linear_read
#print axioms rest_actual_magnetic_first_linear_read
end
end EMClassification.Tod3.RestHarmonic
