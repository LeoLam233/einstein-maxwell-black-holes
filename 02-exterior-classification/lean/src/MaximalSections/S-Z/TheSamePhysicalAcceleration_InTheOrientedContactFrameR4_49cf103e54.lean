
import C30RSeatHorizontalPhysicalLapseFlux
import C30RSeatHorizontalTwoFieldRaychaudhuriR3
import C30RSeatHorizontalMaxwellEnergy
import C30RSeatHorizontalSignedNorm

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

attribute [local irreducible] chartVectorDivergence c30rSourceRankField c30rTrueRankedNormal
  c30rTrueHorizontalCurvature c30rOriginalMeasuredGraphLapse

/-- On the same genuinely horizontally maximal height, the divergence
of its measured lapse times its actual acceleration is the true
Raychaudhuri normal energy in the same oriented frame as both
Maxwell contact rows. In particular the twist term is negative
and uses exactly the axial vector of the physical horizontal
curvature, with no independent scalar curvature or energy input. -/
theorem c30rTod5_the_original_lapse_weighted_acceleration_pays_its_actual_two_field_Raychaudhuri_in_the_same_contact_frame
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : ContDiffAt ℝ ∞ w x)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
    (max : ∀ᶠ y in 𝓝 x,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w y)
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w x))
    (jac : IsUnit (actualChartJacobian F (c30rHeightPoint w x)).det)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ),F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w x),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y)
    (C : Matrix Ix3 Ix3 ℝ) (c0 : IsUnit C.det) :
    let I := c30rHeightPoint w
    let z := I x
    let t := Real.arccos s
    let v := c30rReadOne F l
    let g := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E₀ := c30rNativeHorizontalGraphColumn D Q p s v w z
    let e := fun i : Ix3=>∑ j,C j i • E₀ j
    let T : Ix4→SpaceTimeModel := Fin.cases (n z) e
    let J := (normFrameRows T).transpose
    let ε := c30rOrientationOfFrame (actualChartJacobian F z)
    let h := c30rTrueInducedHorizontalGram D Q p s w
    let Ω := c30rTrueHorizontalCurvature D Q p s w x
    let c := c30rAxialTrueTwist (C.transpose*Ω*C)
    let K := c30rLeviCivitaShape g n z E₀
    let k := C.transpose*K*C
    let acc := fun y=>chartCovariantVectorSlot g n y (n y)
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let U : SpaceModel→V3 := fun y i=>N y*acc (I y) i.succ
    let R₁ := actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
    let R₂ := actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
    let E := actualPairElectricWritten R₂ z J
    let B := actualPairMagneticWritten g R₂ z J ε
    let E₁ := actualPairElectricWritten R₁ z J
    let B₁ := actualPairMagneticWritten g R₁ z J ε
    (C.transpose*h x*C=1) →
    (∀ i j,chartB g z (T i) (T j)=normDFrame i j) →
    0<ε*J.det →
    DifferentiableAt ℝ N x →
    (∀ i,DifferentiableAt ℝ (fun y=>U y i) x) ∧
    actualHorizontalIntrinsicDivergence h U x=
      N x*(matrixSq k-(N x)^2/2*sq3 c+sq3 E+sq3 B+(sq3 E₁+sq3 B₁)) := by
  intro I z t v g n E₀ e T J ε h Ω c K k acc N U R₁ R₂ E B E₁ B₁ gram ortho oj Nd
  let L : Matrix Ix3 Ix3 ℝ := C⁻¹
  let G := c30rGSharpFromOriginal D Q p s
  let slope := c30rHeightSlope w
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have wd₂ : ContDiffAt ℝ 2 w x := wd.of_le (by norm_num)
  have wd₁ : DifferentiableAt ℝ w x := wd₂.differentiableAt (by norm_num)
  have id : DifferentiableAt ℝ I x :=
    actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp x (wd₁.prodMk differentiableAt_id)
  have wz : ContDiffAt ℝ ∞ w (c30rSpatialProjection z) :=
    (show c30rSpatialProjection z=x from c30rHeightPoint_spatial w x).symm ▸ wd
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    (wz.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨norm,vd,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  obtain ⟨_,gn,sy,nD,_⟩:=c30rActualRankFieldAndNormalJets D Q p s sc w z hz hf dd hp v norm vd
  have vs (i : Ix4) : ContDiffAt ℝ ∞ (fun y=>v y i) z :=
    c30rGraphGaugeIsSmoothInTheSameRegister W Q s l good F z fs phys.self_of_nhds.1 i
  obtain ⟨gS,nS⟩:=c30rTrueSmoothRankAndNormal D Q p s sc w z wz hz hf hp v vs
  obtain ⟨_,ΓD,_,_,_⟩:=c30rWrittenMetricC2CreatesItsConnection g z (gS.of_le (by norm_num)) gn.ne sy
  have accD : DifferentiableAt ℝ acc z := by
    change DifferentiableAt ℝ (fun y=>fderiv ℝ n y (n y)+chartGamma g y (n y) (n y)) z
    exact (((nS.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).clm_apply nD).add
      ((ΓD.clm_apply nD).clm_apply nD)
  have UJ (i : Ix3) : DifferentiableAt ℝ (fun y=>U y i) x := by
    let col : SpaceTimeModel→ℝ := fun y=>acc y i.succ
    have colD : DifferentiableAt ℝ col z :=
      (axisRead i.succ).differentiableAt.comp z accD
    have pullD : DifferentiableAt ℝ (col∘I) x := colD.comp x id
    change DifferentiableAt ℝ (fun y=>N y*(col∘I) y) x
    exact Nd.mul pullD
  have L0 : IsUnit L.det := by
    rw [show L=C⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact c0.inv
  have lc : L*C=1 := Matrix.nonsing_inv_mul C c0
  have cl : C*L=1 := Matrix.mul_nonsing_inv C c0
  have inv : L⁻¹=C := by
    calc
      _=L⁻¹*(L*C) := by rw [lc,Matrix.mul_one]
      _=(L⁻¹*L)*C := by simp only [Matrix.mul_assoc]
      _=_ := by rw [Matrix.nonsing_inv_mul L L0,Matrix.one_mul]
  have lh : L.transpose*L=h x := by
    calc
      _=L.transpose*(C.transpose*h x*C)*L := by rw [gram,Matrix.mul_one]
      _=(C*L).transpose*h x*(C*L) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _=_ := by rw [cl,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  have ks : K.transpose=K := by
    ext i j
    change (2:ℝ)⁻¹*(chartB g z (E₀ j) (chartCovariantVectorSlot g n z (E₀ i))+
      chartB g z (E₀ i) (chartCovariantVectorSlot g n z (E₀ j)))=
      (2:ℝ)⁻¹*(chartB g z (E₀ i) (chartCovariantVectorSlot g n z (E₀ j))+
      chartB g z (E₀ j) (chartCovariantVectorSlot g n z (E₀ i)))
    ring
  have os : Ω.transpose= -Ω := by
    ext i j
    exact c30rTrueHorizontalCurvatureSkew D Q p s w x j i
  have shape : (((h x)⁻¹*K)*((h x)⁻¹*K)).trace+(N x/2)^2*(((h x)⁻¹*Ω)*((h x)⁻¹*Ω)).trace=
      matrixSq k-(N x)^2/2*sq3 c := by
    have a := c30rRegisteredTraceReadsTheActualSignedNorm (h x) L K Ω (N x) L0 lh ks os
    dsimp only at a
    rw [inv] at a
    have literal :
        (((h x)⁻¹*K)*((h x)⁻¹*K)).trace+
          (N x/2)^2*(((h x)⁻¹*Ω)*((h x)⁻¹*Ω)).trace=
        matrixSq k-(N x)^2*sq3 c/2 := a
    rw [literal]
    ring
  obtain ⟨_,ua,va,source⟩:=c30rOriginalSourceRicciContainsItsOwnRegisteredTwoForms D Q p s sc z hz hf
    W l F orient good fs jac time phys
  have eps : ε=1 ∨ ε= -1 := by
    change (if 0<(actualChartJacobian F z).det then (1:ℝ) else -1)=1 ∨
      (if 0<(actualChartJacobian F z).det then (1:ℝ) else -1)= -1
    split <;> simp
  have sgn : c30rOrientationOfFrame J=ε := by
    rcases eps with a|a
    · have p : 0<J.det := by simpa only [a,one_mul] using oj
      change (if 0<J.det then (1:ℝ) else -1)=ε
      rw [if_pos p,a]
    · have p : ¬0<J.det := by
        have b : 0< -J.det := by simpa only [a,neg_one_mul] using oj
        linarith
      change (if 0<J.det then (1:ℝ) else -1)=ε
      rw [if_neg p,a]
  have ric:= (c30rRicciNormalContractionIsTheActualFourSquares g R₁ R₂ z T ortho gn source ua va).2.2
  have rin : (∑ i : Ix4,∑ j : Ix4,ricci g z i j*n z i*n z j)=
      sq3 E₁+sq3 B₁+(sq3 E+sq3 B) := by
    change (∑ i : Ix4,∑ j : Ix4,ricci g z i j*n z i*n z j)=
      sq3 E₁+sq3 (actualPairMagneticWritten g R₁ z J (c30rOrientationOfFrame J))+
      (sq3 E+sq3 (actualPairMagneticWritten g R₂ z J (c30rOrientationOfFrame J))) at ric
    simpa only [sgn] using ric
  have flux := c30rGenuineRegisteredAccelerationPaysItsOwnIntrinsicLapseDivergence D Q p s hs w x wd
    hz hf hp W l F good st fs time phys
  let Jsrc := actualChartJacobian F z
  let src : Matrix Ix4 Ix4 ℝ :=
    Jsrc.transpose * ((2:ℝ) •
      (Matrix.of (emStress (W.c30rMetric Q l t) (readRealTwo (W.c30rFirst Q l t)) (F z))+
       Matrix.of (emStress (W.c30rMetric Q l t) (readRealTwo (W.c30rSecond Q l t)) (F z)))) * Jsrc
  have stress : Matrix.of (ricci g z)=src :=
    c30rActualRankRicciIsItsRegisteredTwoMaxwellStress D Q p s sc z hz hf W l F
      orient good fs jac time phys
  have slot (i j : Ix4) : src i j=ricci g z i j :=
    congrArg (fun P : Matrix Ix4 Ix4 ℝ=>P i j) stress.symm
  let S : ℝ :=
    (((h x)⁻¹*K)*((h x)⁻¹*K)).trace+(N x/2)^2*(((h x)⁻¹*Ω)*((h x)⁻¹*Ω)).trace
  have sourceRay : chartVectorDivergence g acc z=S+
      ∑ i : Ix4,∑ j : Ix4,src i j*n z i*n z j :=
    c30rSameTrueHorizontalHeightPaysItsFullTwoFieldRaychaudhuri D Q p s hs w x wd
      hz hf hp max W l F orient good st fs time phys jac
  have ray : chartVectorDivergence g acc z=S+
      ∑ i : Ix4,∑ j : Ix4,ricci g z i j*n z i*n z j := by
    simpa only [slot] using sourceRay
  have shapeRead : S=matrixSq k-(N x)^2/2*sq3 c := shape
  refine ⟨UJ,?_⟩
  change actualHorizontalIntrinsicDivergence h U x=N x*chartVectorDivergence g acc z at flux
  rw [flux,ray,shapeRead,rin]
  congr 1
  ac_rfl

#print axioms c30rTod5_the_original_lapse_weighted_acceleration_pays_its_actual_two_field_Raychaudhuri_in_the_same_contact_frame
end
end EMClassification.Tod4
