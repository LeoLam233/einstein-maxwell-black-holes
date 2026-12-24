import integration_tod3.StationaryActualBoxOriginalEquations
import integration_tod3.StationaryActualOriginalRegularity
import integration_tod3.StationaryActualWrittenSelfDual

/-! Split complex notation for the actual real forms. Closure,
regularity and the Hodge square are derived from the physical
rows and the true Lorentz frame, not assumed at the §5 input. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section

def actualComplexPair (F G : Cov2) (x : SpaceTimeModel) : Two :=
  fun i j=>⟨F x i j,G x i j⟩
def actualWrittenComplexField (g F : Cov2) : SpaceTimeModel→Two :=
  actualComplexPair F (hodgeTwo g F)

theorem actual_coordinatePull_alt (B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (h : (B (f x)).transpose= -B (f x)) :
    (actualCoordinatePull f B x).transpose= -actualCoordinatePull f B x := by
  unfold actualCoordinatePull
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h]
  noncomm_ring

theorem actual_complexPair_skew (B D : Cov2) (x : SpaceTimeModel)
    (hB : (B x).transpose= -B x) (hD : (D x).transpose= -D x) :
    skew (actualComplexPair B D x) := by
  intro i j
  apply Complex.ext
  · exact congrArg (fun K : Mat=>K j i) hB
  · exact congrArg (fun K : Mat=>K j i) hD

theorem actual_complexPair_smooth (F G : Cov2) (V : Set SpaceTimeModel)
    (hF : ∀ i j,ContDiffOn ℝ ∞ (fun x=>F x i j) V)
    (hG : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) V) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>actualComplexPair F G x i j) V := by
  have R : ContDiffOn ℝ ∞ (fun x=>(F x i j : ℂ)) V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hF i j)
  have I : ContDiffOn ℝ ∞ (fun x=>(G x i j : ℂ)) V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hG i j)
  have e : (fun x=>actualComplexPair F G x i j)=(fun x=>(F x i j:ℂ)+Complex.I*(G x i j:ℂ)) := by
    funext x
    apply Complex.ext <;> simp [actualComplexPair,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [e]
  exact R.add (contDiffOn_const.mul I)

theorem actual_complexField_selfDual_of_frame
    (g F : Cov2) (x : SpaceTimeModel) (J : Mat) (hJ : IsUnit J.det)
    (hMet : g x=J.transpose*Tod4.ηLorentzFour*J)
    (alt : (F x).transpose= -F x) :
    IsWrittenSelfDual g (actualWrittenComplexField g F) x := by
  have hs (i j : Ix4) : F x i j= -F x j i := congrArg (fun K : Mat=>K j i) alt
  have P := Tod4.physicalPointDual_square_in_real_frame (g x) (F x) J 1 (Or.inl rfl) hJ hMet hs
  have one (D : Cov2) : Tod4.physicalPointDual (g x) (D x) 1=hodgeTwo g D x := by
    ext i j
    simpa only [one_mul] using Tod4.physicalPointDual_eq_coord g D x 1 i j
  rw [one F,one (hodgeTwo g F)] at P
  exact ⟨rfl,P⟩

theorem actual_closed_of_real_imaginary_closed (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (pd : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x)
    (re : ∀ i j k,exteriorDerivative (readRealTwo P) x i j k=0)
    (im : ∀ i j k,exteriorDerivative (readImagTwo P) x i j k=0) :
    dTwo (dChartTwo P x)=0 := by
  funext i j k
  apply Complex.ext
  · have h := re i j k
    unfold exteriorDerivative readRealTwo at h
    rw [actual_re_chartPartial _ x i (pd j k),actual_re_chartPartial _ x j (pd k i),
      actual_re_chartPartial _ x k (pd i j)] at h
    simpa only [dTwo,dChartTwo,Complex.add_re,Pi.zero_apply,Complex.zero_re] using h
  · have h := im i j k
    unfold exteriorDerivative readImagTwo at h
    rw [actual_im_chartPartial _ x i (pd j k),actual_im_chartPartial _ x j (pd k i),
      actual_im_chartPartial _ x k (pd i j)] at h
    simpa only [dTwo,dChartTwo,Complex.add_im,Pi.zero_apply,Complex.zero_im] using h

theorem actual_hodge_written_stationary (g F : Cov2)
    (V : Set SpaceTimeModel)
    (hG : ∀ a b,translationInvariantOn (eAxis 0) (fun x=>g x a b) V)
    (hF : ∀ a b,translationInvariantOn (eAxis 0) (fun x=>F x a b) V) (i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>hodgeTwo g F y i j) V := by
  intro t x hx ht
  have G : g (x+t • eAxis 0)=g x := by ext a b; exact hG a b t x hx ht
  have B : F (x+t • eAxis 0)=F x := by ext a b; exact hF a b t x hx ht
  have P (z : SpaceTimeModel) : hodgeTwo g F z i j=Tod4.physicalPointDual (g z) (F z) 1 i j := by
    simpa only [one_mul] using (Tod4.physicalPointDual_eq_coord g F z 1 i j).symm
  change hodgeTwo g F (x+t • eAxis 0) i j=hodgeTwo g F x i j
  rw [P,P,G,B]

#print axioms actual_complexPair_smooth
#print axioms actual_complexField_selfDual_of_frame
#print axioms actual_closed_of_real_imaginary_closed
#print axioms actual_hodge_written_stationary
end
end EMClassification.Tod3.ChartCovariance

