import integration_tod3.StationaryActualMovedKillingRead
import integration_tod3.PairedFluxActualHorizontalGaussSlot
import TOD4_HORIZONTAL_ACTUAL_RANK_VECTORS_R2
import TOD4_ACTUAL_DUAL_JETS_R5

/-! Pure shifted Killing field in C30R Eq. (shifted-killing).
In contrast with Eq. (mc), it does not contain the extra Θ term.
Both the lapse's mixed-normal row and Gauss' spatial row use this one field. -/
namespace EMClassification.Tod3.SwitchedFlux
open Tod4 PairedGeometry StationaryTransform StationaryRicci
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_registered_shiftedKilling_is_true_written_exterior
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hf : stationaryNorm (g x) stationTime=1-2*(U x).re+Complex.normSq (Φ x))
    (hχ : chiAngle (U x) t≠0)
    (Kread : ∀ i j,(registeredMovedKilling g U Φ F H w t x i j).re=
      writtenZetaExterior (writtenStationaryY (registeredAngleMetric g U w t)) x i j) :
    let G := registeredAngleMetric g U w t
    let Z₁ := registeredAngleFirst U Φ F H w t
    let Z₂ := registeredAngleSecond U H w t
    let q₁ := writtenAngleQFirst (U x) (Φ x) t
    let q₂ := writtenAngleQSecond (U x) t
    ∀ i j, Real.sin t*writtenKillingTwo G (fun _=>eAxis 0) x i j=
      2*(q₁.re*(Z₁ x i j).re+q₁.im*(Z₁ x i j).im+
        q₂.re*(Z₂ x i j).re+q₂.im*(Z₂ x i j).im) := by
  intro G Z₁ Z₂ q₁ q₂ i j
  have C := congrArg (fun Z : Two=>(Z i j).re)
    (actual_registered_shiftedKilling_identity g U Φ F H w t x hf hχ)
  change (star q₁*Z₁ x i j+star q₂*Z₂ x i j).re=
    ((sinAngle t/2)*registeredMovedKilling g U Φ F H w t x i j).re at C
  have y : writtenStationaryY G=writtenKillingOne G (fun _=>eAxis 0) := by
    funext z a
    change G z 0 a=chartB G z (eAxis 0) (eAxis a)
    exact (chartB_axes _ _ _ _).symm
  have K : (registeredMovedKilling g U Φ F H w t x i j).re=
      writtenKillingTwo G (fun _=>eAxis 0) x i j := by
    rw [Kread i j,y]
    rfl
  have A : sinAngle t/2=((Real.sin t/2:ℝ):ℂ) := by
    simp only [sinAngle,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [A] at C
  simp only [Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,K] at C
  linarith only [C]

theorem actual_shiftedKilling_normal_frame_rows
    (G F F₁ : Cov2) (Y : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (J : FourMatrix) (s p b a j : ℝ)
    (hs : s=1 ∨ s= -1) (hg : (G x).det<0)
    (hJ : 0<s*J.det) (hMet : ηLorentzFour=J.transpose*G x*J)
    (alt : ∀ i k,F x i k= -F x k i) (alt₁ : ∀ i k,F₁ x i k= -F₁ x k i)
    (D : ∀ i k,writtenKillingTwo G Y x i k=2*
      (a*F₁ x i k+j*physicalPointDual (G x) (F₁ x) s i k-
        p*F x i k+b*physicalPointDual (G x) (F x) s i k)) :
    let E := actualPairElectricWritten F x J
    let B := actualPairMagneticWritten G F x J s
    let E₁ := actualPairElectricWritten F₁ x J
    let B₁ := actualPairMagneticWritten G F₁ x J s
    let Q := qRaw a j E₁ B₁
    let V := b • E-(-p) • B-Q
    let K := J.transpose*writtenKillingTwo G Y x*J
    (∀ i : Ix3,K i.succ 0/2= -p*E i+b*B i+a*E₁ i+j*B₁ i) ∧
    (∀ i k : Ix3,K i.succ k.succ/2=horizontalCurvatureMatrix V i k) := by
  intro E B E₁ B₁ Q V K
  let L := J.transpose*F x*J
  let M := J.transpose*physicalPointDual (G x) (F x) s*J
  let L₁ := J.transpose*F₁ x*J
  let M₁ := J.transpose*physicalPointDual (G x) (F₁ x) s*J
  have hK : writtenKillingTwo G Y x=
      (2:ℝ) • (a • F₁ x+j • physicalPointDual (G x) (F₁ x) s-
        p • F x+b • physicalPointDual (G x) (F x) s) := by
    ext i k
    exact D i k
  have P : K=(2:ℝ) • (a • L₁+j • M₁-p • L+b • M) := by
    unfold K L M L₁ M₁
    rw [hK]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc]
  have altP (B : FourMatrix) (hB : ∀ u v,B u v= -B v u) (i : Ix3) :
      (J.transpose*B*J) i.succ 0= -(J.transpose*B*J) 0 i.succ := by
    have hB₀ : B.transpose= -B := by ext u v; exact hB v u
    have Q : (J.transpose*B*J).transpose= -(J.transpose*B*J) := by
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hB₀]
      simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    exact congrArg (fun W : FourMatrix=>W 0 i.succ) Q
  have altH (B : FourMatrix) (u v : Ix4) :
      physicalPointDual (G x) B s u v= -physicalPointDual (G x) B s v u :=
    by
      unfold physicalPointDual signedHodgeMatrix
      simp_rw [leviCivita_skew_first_pair v u,neg_mul,Finset.sum_neg_distrib,mul_neg]
  constructor
  · intro i
    rw [P]
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    have e₀ : L i.succ 0=E i := altP (F x) alt i
    have e₁ : L₁ i.succ 0=E₁ i := altP (F₁ x) alt₁ i
    have e₂ : M i.succ 0=B i := altP (physicalPointDual (G x) (F x) s) (altH (F x)) i
    have e₃ : M₁ i.succ 0=B₁ i := altP (physicalPointDual (G x) (F₁ x) s) (altH (F₁ x)) i
    rw [e₀,e₁,e₂,e₃]
    change 2*(a*E₁ i+j*B₁ i-p*E i+b*B i)/2=_
    ring
  · intro i k
    have H₂ := actualNormalFrame_reads_spatial_Maxwell (G x) (F x) J s hs hg hJ hMet alt i k
    have H₁ := actualNormalFrame_reads_spatial_Maxwell (G x) (F₁ x) J s hs hg hJ hMet alt₁ i k
    change L i.succ k.succ= -horizontalCurvatureMatrix B i k ∧
      M i.succ k.succ=horizontalCurvatureMatrix E i k at H₂
    change L₁ i.succ k.succ= -horizontalCurvatureMatrix B₁ i k ∧
      M₁ i.succ k.succ=horizontalCurvatureMatrix E₁ i k at H₁
    rw [P]
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,H₂.1,H₂.2,H₁.1,H₁.2]
    fin_cases i <;> fin_cases k <;>
      simp [horizontalCurvatureMatrix,V,Q,qRaw] <;> ring

#print axioms actual_registered_shiftedKilling_is_true_written_exterior
#print axioms actual_shiftedKilling_normal_frame_rows
end
end EMClassification.Tod3.SwitchedFlux