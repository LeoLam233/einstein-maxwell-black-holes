import TOD4_HORIZONTAL_ACTUAL_GAUSS_SAME_CHART_INTEGRATED_R5
import integration_tod3.PairedFluxPhysicalSides
import integration_tod3.SpinActualNativeFullScalarCurvature
import integration_tod3.PairedFluxTracefree

/-! The actual same-field horizontal Gauss theorem supplies the
exact scalar entry of C30R §8. The slot is instantiated with the
original F and F₁ on one real geometric normal frame, including
the actual Maxwell sign and the original rotation term. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

def actualPairElectricWritten (F : Cov2) (x : SpaceTimeModel) (J : Matrix Ix4 Ix4 ℝ) : V3 :=
  sameNormalElectric (J.transpose*F x*J)

def actualPairMagneticWritten (g F : Cov2) (x : SpaceTimeModel)
    (J : Matrix Ix4 Ix4 ℝ) (s : ℝ) : V3 :=
  sameNormalElectric (J.transpose*physicalPointDual (g x) (F x) s*J)

def actualPairedSlotOfSameFields
    (K : M3) (X c E₁ B₁ B : V3) (a j p n m b : ℝ)
    (nn : 0≤n) (nm : n≤m) (mp : 0<m)
    (mass : m=p+1-(a^2+j^2)/2)
    (W : sq3 X+b^2=1+n^2-p^2-(a^2+j^2))
    (curv : B+qRaw a j E₁ B₁=m • c) : ActualPairSlot where
  a := a
  j := j
  p := p
  n := n
  m := m
  W₀ := sq3 X+b^2
  K₂ := matrixSq K
  E₁ := E₁
  B₁ := B₁
  magnetic := B
  c := c
  lapse_nonneg := nn
  lapse_compare := nm
  m_pos := mp
  W_nonneg := add_nonneg (norm_sq3_nonneg _) (sq_nonneg _)
  K_nonneg := matrixSq_nonneg K
  m_exact := mass
  W_exact := W
  B_exact := (eq_sub_iff_add_eq.mpr curv)

theorem actual_horizontal_Gauss_produces_paired_scalar_row
    (G F F₁ : Cov2) (h : SpatialCov2) (π : SpaceTimeModel→L[ℝ]SpaceModel)
    (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n Y : SpaceTimeModel→SpaceTimeModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (A : Ix3→Ix3→SpaceTimeModel→ℝ)
    (X c : SpaceModel→V3) (K : M3) (N b p a j m : ℝ) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (hR : ∀ i,ContDiffAt ℝ (1+1) (e i) x)
    (hΩ : ∀ i j,chartTrueFieldBracket (e i) (e j) x=horizontalCurvatureMatrix (c (π x)) i j • Y x)
    (hSplit : ∀ i j,(fun y=>normChartNabla G (e j) y (e i y)) =ᶠ[𝓝 x]
      (fun y=>(∑ b : Ix3,P i j b y • e b y)+A i j y • n y))
    (orth : ∀ a b,chartB G x (actualHorizontalGaussFullFrame e n x a)
      (actualHorizontalGaussFullFrame e n x b)=normDFrame a b)
    (hPS : ∀ i j k,DifferentiableAt ℝ (P i j k) x)
    (hAS : ∀ i j,DifferentiableAt ℝ (A i j) x) (hn : DifferentiableAt ℝ n x)
    (hNor : ∀ i l,chartB G x (normChartNabla G n x (e i x)) (e l x)=A i l x)
    (hSym : ∀ i j,K i j=K j i) (hTr : (∑ i : Ix3,K i i)=0)
    (hA : ∀ i j,A i j x=K i j+(N/2)*horizontalCurvatureMatrix (c (π x)) i j)
    (normal : h (π x)=1)
    (hN : ∀ u v,normCutIntrinsicGamma h (π x) u v=0)
    (hV : ∀ i,π (e i x)=endUnitAxis i)
    (hG : ∀ i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) (π x))
    (hC : ∀ i j k,DifferentiableAt ℝ (fun z=>horizontalContorsionSlot (X z) (c z) i j k) (π x))
    (hP : ∀ i j k,P i j k=ᶠ[𝓝 x] fun z=>actualHorizontalSpatialGammaSlots h i j k (π z)+
      horizontalContorsionSlot (X (π z)) (c (π z)) i j k)
    (s : ℝ) (hs : s=1 ∨ s= -1) (hg : (G x).det<0)
    (hJ : 0<s*(normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose.det)
    (eq : ∀ i k,ricci G x i k=2*emStress G F x i k+2*emStress G F₁ x i k)
    (alt : ∀ i k,F x i k= -F x k i) (alt₁ : ∀ i k,F₁ x i k= -F₁ x k i)
    (nn : 0≤N) (nm : N≤m) (mp : 0<m)
    (mass : m=p+1-(a^2+j^2)/2)
    (W : sq3 (X (π x))+b^2=1+N^2-p^2-(a^2+j^2))
    (curv : let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
      actualPairMagneticWritten G F x J s+
        qRaw a j (actualPairElectricWritten F₁ x J) (actualPairMagneticWritten G F₁ x J s)=m • c (π x))
    (hY : let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
      let V := b • actualPairElectricWritten F x J-(-p) • actualPairMagneticWritten G F x J s-
        qRaw a j (actualPairElectricWritten F₁ x J) (actualPairMagneticWritten G F₁ x J s)
      ∀ i j,chartB G x (normChartNabla G (e j) x (Y x)) (e i x)= -horizontalCurvatureMatrix V i j) :
    let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    let S := actualPairedSlotOfSameFields K (X (π x)) (c (π x)) (actualPairElectricWritten F₁ x J)
      (actualPairMagneticWritten G F₁ x J s) (actualPairMagneticWritten G F x J s) a j p N m b nn nm mp mass W curv
    halfScalarCurvature S (actualPairElectricWritten F x J) (X (π x)) b
      (actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) (π x))=
      actualNativeFullScalarCurvature h (π x)/2 := by
  intro J S
  have H := actualHorizontal_Gauss_authenticated_same_chart G F F₁ h π e n Y P A X c K N b (-p) a j x
    M near hR hΩ hSplit orth hPS hAS hn hNor hSym hA normal hN hV hG hC hP s hs hg hJ eq alt alt₁
  have B := H hY
  change actualHorizontalIntrinsicScalar h (π x)/2=
    sq3 (actualPairElectricWritten F x J)+sq3 (actualPairMagneticWritten G F x J s)+
      (sq3 (actualPairElectricWritten F₁ x J)+sq3 (actualPairMagneticWritten G F₁ x J s))+
      (matrixSq K-(∑ i : Ix3,K i i)^2)/2-
      actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) (π x)-
      (N^2*sq3 (c (π x))+(dot3 (X (π x)) (c (π x)))^2)/4+
      dot3 (c (π x)) ((-p) • actualPairMagneticWritten G F x J s+
        qRaw a j (actualPairElectricWritten F₁ x J) (actualPairMagneticWritten G F₁ x J s)-
          b • actualPairElectricWritten F x J) at B
  rw [actual_native_full_scalar_reads_normal_coordinate_value h (π x) normal,B,hTr]
  simp only [halfScalarCurvature,S,actualPairedSlotOfSameFields,zero_pow (by decide : 2≠0),sub_zero,dot3]
  ring

#print axioms actualPairedSlotOfSameFields
#print axioms actual_horizontal_Gauss_produces_paired_scalar_row
end
end EMClassification.Tod3.SwitchedFlux