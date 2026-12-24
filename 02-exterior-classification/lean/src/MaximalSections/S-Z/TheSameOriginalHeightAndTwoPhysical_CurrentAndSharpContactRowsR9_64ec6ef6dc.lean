
import C30RTod5TheNativeErnstMassAndNormalizedClockAreExactlyTheOriginalGapOnTheSamePhysicalRoomR5
import C30RTod5TheSameTrueHorizontalShapeShiftAndLapseReadTheirExactOrientedContactFrameR9
import C30RTod5TheOriginalPositiveParameterHeightPaysTheActualHorizontalMaxwellCurvatureInItsOwnNativeGraphR3
import C30RTod5TheActualPrimitiveCurvatureAndSameTwoPhysicalFieldsGiveTheNativeMCRowR3
import C30RTod5TheSameOrientedMaxwellSlotsReadTheirOwnElectricAndMagneticKillingDerivativesR2
import C30RTod5TheSameActualNativeErnstScalarsDifferentiateToTheirOwnFourPhysicalKillingRowsR5
import C30RTod5BothRealAndDualMaxwellFormsOfTheSamePhysicalRoomAreClosedInTheActualNativeChartR8
import C30RTod5TheShiftedKillingRowsOfTheSameTwoFieldsPayTheActualContactDifferentialR5
import C30RSeatHorizontalNativeSmoothRank
import C30RSeatHorizontalConnectionJet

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

private theorem c30rTod5_replace_native_pair_by_same_physical_point_matrix
    (U V : Cov2) (z a b : SpaceTimeModel) (h : U z=V z) :
    chartB U z a b=chartB V z a b := by simp only [chartB_eval,h]

private theorem c30rTod5_pair_same_physical_unit_clock_length
    (g : Cov2) (z n Y : SpaceTimeModel) (e : Ix3→SpaceTimeModel) (N : ℝ) (X : V3)
    (split : Y=N • n+∑ i,X i • e i)
    (ortho : ∀ i j,chartB g z (Fin.cases n e i) (Fin.cases n e j)=normDFrame i j) :
    chartB g z Y Y= -(N^2)+sq3 X := by
  have n0 : chartB g z n n= -1 := ortho 0 0
  have nr (i : Ix3) : chartB g z n (e i)=0 := by
    have u := ortho 0 i.succ
    simpa only [Fin.cases_zero,Fin.cases_succ,normDFrame,Matrix.diagonal_apply,
      Ne.symm i.succ_ne_zero,if_false] using u
  have nl (i : Ix3) : chartB g z (e i) n=0 := by
    have u := ortho i.succ 0
    simpa only [Fin.cases_zero,Fin.cases_succ,normDFrame,Matrix.diagonal_apply,
      i.succ_ne_zero,if_false] using u
  have eij (i j : Ix3) : chartB g z (e i) (e j)=(1:Matrix Ix3 Ix3 ℝ) i j := by
    have v := ortho i.succ j.succ
    change chartB g z (e i) (e j)=normDFrame i.succ j.succ at v
    rw [v]
    by_cases a:i=j <;> simp [a,normDFrame,Matrix.diagonal_apply,normFrameSign,Matrix.one_apply]
  have pick (i : Ix3) : (∑ j : Ix3,if j=i then X j else 0)=X i := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
    · intro j _ ne
      rw [if_neg ne]
    · intro no
      exact (no (Finset.mem_univ i)).elim
  rw [split]
  simp only [map_add,map_sum,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,n0,nl,nr,zero_mul,mul_zero,Finset.sum_const_zero,
    zero_add,add_zero,sq3,dot3,eij,Matrix.one_apply,mul_ite,mul_one]
  simp_rw [pick]
  rw [Fin.sum_univ_three]
  ring

attribute [local irreducible] chartB chartCovariantVectorSlot c30rSourceRankField
  c30rTrueRankedNormal c30rNativeHorizontalGraphColumn c30rLeviCivitaShape
  c30rTrueHorizontalCurvature c30rOriginalMeasuredGraphLapse

/-- The contact differential, its geometric current and the electric
elimination row of C30R §7, evaluated on the same smooth original
height and the same registered two physical Maxwell fields. The
mass and lapse in the squared gap are the ones already in the sharp
pressure problem. The flux is the actual intrinsic current, not a
vector introduced to make the divergence identity hold. -/
theorem c30rTod5_the_true_original_height_and_same_two_physical_Maxwell_fields_pay_the_exact_native_gap_current_and_contact_rows
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : ContDiffAt ℝ ∞ w x)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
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
    let Ω := c30rTrueHorizontalCurvature D Q p s w
    let c := c30rAxialTrueTwist ((Matrix.transpose C)*Ω x*C)
    let k := (Matrix.transpose C)*c30rLeviCivitaShape g n z E₀*C
    let X₀ := c30rGenuineHorizontalShift D Q p s w
    let X := C⁻¹ *ᵥ X₀ x
    let Z := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ X₀ y)
    let acc : V3 := fun i=>chartCovariantVectorSlot g n z (n z) i.succ
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let m := c30rTod5MeasuredContactMass D Q p s w
    let gap := fun y=>m y^2-N y^2
    let S₁ := fun y=>writtenAngleQFirst (W.c30rU Q (F y)) (W.originalPhi Q.a Q.b (F y)) t
    let S₂ := fun y=>writtenAngleQSecond (W.c30rU Q (F y)) t
    let p₁ := fun y=>(S₁ (I y)).re
    let j₁ := fun y=>(S₁ (I y)).im
    let b₂ := fun y=>(S₂ (I y)).im
    let r := fun y=>1-(p₁ y^2+j₁ y^2)/2
    let R₁ := actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
    let R₂ := actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
    let E := actualPairElectricWritten R₂ z J
    let B := actualPairMagneticWritten g R₂ z J ε
    let E₁ := actualPairElectricWritten R₁ z J
    let B₁ := actualPairMagneticWritten g R₁ z J ε
    let P := pRaw (p₁ x) (j₁ x) E₁ B₁
    let d (u : SpaceModel→ℝ) := (Matrix.transpose C) *ᵥ (fun i=>fderiv ℝ u x (endUnitAxis i))
    let dNative (u : SpaceTimeModel→ℝ) := (Matrix.transpose C) *ᵥ (fun i=>fderiv ℝ u z (E₀ i))
    ((Matrix.transpose C)*h x*C=1) →
    (∀ i j,chartB g z (T i) (T j)=normDFrame i j) →
    0<ε*J.det →
    0<N x ∧ 0<m x ∧
    DifferentiableAt ℝ N x ∧ DifferentiableAt ℝ m x ∧ DifferentiableAt ℝ p₁ x ∧ DifferentiableAt ℝ j₁ x ∧
    B+qRaw (p₁ x) (j₁ x) E₁ B₁=m x • c ∧
    d m=N x • (E+P)-m x • cross3 X c ∧
    d p₁=horizontalElectricDerivative (N x) X E₁ B₁ ∧
    d j₁=horizontalMagneticDerivative (N x) X E₁ B₁ ∧
    d b₂=horizontalMagneticDerivative (N x) X E B ∧
    dNative (fun y=>(S₁ y).re)=d p₁ ∧ dNative (fun y=>(S₁ y).im)=d j₁ ∧
    dNative (fun y=>(S₂ y).im)=d b₂ ∧
    actualHorizontalContactIntrinsicCurrent h N gap Z x=m x • (C *ᵥ (E+P))-N x • acc ∧
    (2*N x)⁻¹ • d gap=r x • E+(1+m x) • P+matrixAt k X+
      b₂ x • B+(N x/2-(m x)^2/N x) • cross3 X c ∧
    sq3 X=2*m x*r x-(p₁ x^2+j₁ x^2)^2/4-b₂ x^2-gap x := by
  intro I z t v g n E₀ e T J ε h Ω c k X₀ X Z acc N m gap S₁ S₂ p₁ j₁ b₂ r R₁ R₂ E B E₁ B₁ P d dNative gram ortho oj
  let a := Real.sqrt (1-s^2)
  let Y := a • eAxis 0
  let p₄ := fun y=>(S₁ y).re
  let j₄ := fun y=>(S₁ y).im
  let b₄ := fun y=>(S₂ y).im
  let A₄ := fun y=>(S₂ y).re
  let N₄ := fun y=> -chartB g y (n y) Y
  let m₄ := fun y=>1-A₄ y-(p₄ y^2+j₄ y^2)/2
  let q₄ := fun y=>m₄ y^2-N₄ y^2
  let mass := fun y=>c30rLocalMassRead s (c30rSourceL D Q p s y)
  let I₁ := actualCoordinatePull F (readImagTwo (W.c30rFirst Q l t))
  let I₂ := actualCoordinatePull F (readImagTwo (W.c30rSecond Q l t))
  let H₁ := fun y=>physicalPointDual (g y) (R₁ y) ε
  let H₂ := fun y=>physicalPointDual (g y) (R₂ y) ε
  let d₄ (u : SpaceTimeModel→ℝ) : V3 := fun i=>fderiv ℝ u z (e i)
  let G := c30rGSharpFromOriginal D Q p s
  let slope := c30rHeightSlope w
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have w₂ : ContDiffAt ℝ 2 w x := wd.of_le (by norm_num)
  have w₁ : DifferentiableAt ℝ w x := w₂.differentiableAt (by norm_num)
  have iD : DifferentiableAt ℝ I x :=
    actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp x (w₁.prodMk differentiableAt_id)
  obtain ⟨spl,Nat,Np,Ncol,kS,_,curv,second⟩:=
    c30rTod5_the_actual_oriented_contact_frame_keeps_the_same_native_shape_shift_and_lapse_jet
      D Q p s hs w x w₂ hz hf hp W l F orient good st fs time phys C c0 gram
  have a0 : 0<a := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  obtain ⟨massG,normG⟩:=
    c30rTod5_the_true_original_contact_mass_and_clock_length_are_the_same_native_Ernst_germs
      D Q p s sc z hz hf W l F good st fs time phys
  obtain ⟨massD,md,mp,mCol⟩:=c30rTod5_the_same_true_contact_mass_derivative_uses_the_actual_graph_lift_on_every_horizontal_column
    D Q p s sc w x w₁ v hz hf
  have massAt : m₄ z=m x := massG.self_of_nhds
  obtain ⟨ng,eps,_,dual₁,dual₂,killingEq,_⟩:=
    c30rTod5_the_same_native_rank_metric_gets_its_original_shifted_killing_equation_at_the_true_parameter
      D Q p s sc z hz hf W l F orient good st fs jac time phys
  obtain ⟨_,alt₁,alt₂,_⟩:=c30rOriginalSourceRicciContainsItsOwnRegisteredTwoForms
    D Q p s sc z hz hf W l F orient good fs jac time phys
  have ky (i j : Ix4) : writtenKillingTwo g (fun _=>Y) z i j=
      2*(p₄ z*R₁ z i j+j₄ z*H₁ z i j-(-A₄ z)*R₂ z i j+b₄ z*H₂ z i j) := by
    have eq := congrArg (fun K:R4=>K i j) killingEq
    change _=2*(p₄ z*R₁ z i j+j₄ z*H₁ z i j+A₄ z*R₂ z i j+b₄ z*H₂ z i j) at eq
    linear_combination eq
  have δp : 0<registeredAngleD (W.c30rU Q) t (F z) := by
    rw [c30rRegisteredDOnPhysicalFiber W Q (F z) phys.self_of_nhds.1 s sc,phys.self_of_nhds.2]
    have δ := c30rPhysicalDenominator_interval_floor Q s sc.1 sc.2 _
      (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
    exact (sq_pos_of_pos δ.1).trans_le δ.2.2.1
  have χ : chiAngle (W.c30rU Q (F z)) t≠0 := by
    intro zχ
    change 0<Complex.normSq (chiAngle (W.c30rU Q (F z)) t) at δp
    rw [zχ,map_zero] at δp
    exact lt_irrefl 0 δp
  have readχ : chiAngle (W.c30rU Q (F z)) t=registeredChiParameter (W.c30rU Q) (F z) s := by
    change denominator (W.c30rU Q (F z)) ((Real.cos t:ℝ):ℂ)=_
    rw [show Real.cos t=s from Real.cos_arccos (by linarith only [sc.1]) sc.2]
    rfl
  have normW (y : SpaceTimeModel) (hy : y∈W.dom) :
      l y 0=1-(registeredAngleDenPoly (W.c30rU Q)).eval y s := by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s y hy]
    exact good.2.1 y hy
  have room:=W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ
    Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  obtain ⟨_,_,_,_,_,reg⟩:=actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    room (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary
    s sc.1 sc.2 l good.1 normW good.2.2
  have fields := (reg (F z) phys.self_of_nhds.1 (fun u=>χ (readχ.trans u))).2
  have fs₂ : ContDiffAt ℝ 2 F z := fs.of_le (by norm_num)
  have df := fs₂.differentiableAt (by norm_num)
  obtain ⟨S₁J,S₂J,clockRows⟩:=
    c30rTod5_the_same_original_written_ernst_scalars_pay_their_four_true_native_clock_contractions
      W Q s sc l orient F z df (c30rTimeAffineClockColumn F time z df) phys.self_of_nhds.1 χ fields
  obtain ⟨r₁,i₁,r₂,i₂⟩:=c30rTod5_the_same_registered_electrovac_room_gives_all_four_real_closed_native_books
    W Q s sc l orient good st F z fs₂ phys.self_of_nhds.1 χ
  have pJ : DifferentiableAt ℝ p₄ z := Complex.reCLM.differentiableAt.comp z S₁J
  have jJ : DifferentiableAt ℝ j₄ z := Complex.imCLM.differentiableAt.comp z S₁J
  have AJ : DifferentiableAt ℝ A₄ z := Complex.reCLM.differentiableAt.comp z S₂J
  have bJ : DifferentiableAt ℝ b₄ z := Complex.imCLM.differentiableAt.comp z S₂J
  have h₁ : H₁ z=I₁ z := dual₁
  have h₂ : H₂ z=I₂ z := dual₂
  have rows (U : SpaceTimeModel) :
      fderiv ℝ p₄ z U=chartB R₁ z Y U ∧ fderiv ℝ j₄ z U=chartB H₁ z Y U ∧
      fderiv ℝ A₄ z U=chartB R₂ z Y U ∧ fderiv ℝ b₄ z U=chartB H₂ z Y U := by
    obtain ⟨j₁,j₂,j₃,j₄⟩:=clockRows U
    exact ⟨j₁,j₂.trans (c30rTod5_replace_native_pair_by_same_physical_point_matrix I₁ H₁ z Y U h₁.symm),
      j₃,j₄.trans (c30rTod5_replace_native_pair_by_same_physical_point_matrix I₂ H₂ z Y U h₂.symm)⟩
  have split : Y=N x • n z+∑ i,X i • e i := spl
  have W₁:=c30rTod5_the_same_oriented_Maxwell_contractions_read_the_two_true_contact_derivatives
    g R₁ z (n z) Y e (N x) X ε eps ng alt₁ split oj ortho
  have W₂:=c30rTod5_the_same_oriented_Maxwell_contractions_read_the_two_true_contact_derivatives
    g R₂ z (n z) Y e (N x) X ε eps ng alt₂ split oj ortho
  have Pr : d₄ p₄=horizontalElectricDerivative (N x) X E₁ B₁ :=
    (funext fun i=>(rows (e i)).1).trans W₁.1
  have Jr : d₄ j₄=horizontalMagneticDerivative (N x) X E₁ B₁ :=
    (funext fun i=>(rows (e i)).2.1).trans W₁.2
  have Ar : d₄ A₄=horizontalElectricDerivative (N x) X E B :=
    (funext fun i=>(rows (e i)).2.2.1).trans W₂.1
  have Br : d₄ b₄=horizontalMagneticDerivative (N x) X E B :=
    (funext fun i=>(rows (e i)).2.2.2).trans W₂.2
  have mc0:=c30rTod5_the_original_positive_parameter_maxwell_combination_is_the_same_horizontal_curvature
    D Q p s hs w x wd hz hf hp W l F orient good st fs jac time phys
  have mc : B+qRaw (p₁ x) (j₁ x) E₁ B₁=m x • c :=
    (c30rTod5_actual_primitive_curvature_and_its_same_Maxwell_normal_rows_produce_mc
      g R₂ R₁ z (n z) E₀ C (Ω x) (m x) (p₁ x) (j₁ x) ε eps ng alt₂ alt₁
      (c30rTrueHorizontalCurvatureSkew D Q p s w x) oj ortho mc0).1
  obtain ⟨norm,vd,vt⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have spa : c30rSpatialProjection z=x := c30rHeightPoint_spatial w x
  have wz : ContDiffAt ℝ ∞ w (c30rSpatialProjection z) := spa.symm ▸ wd
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    spa.symm ▸ (w₂.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨jet,neg,sym,nJ,unit⟩:=c30rActualRankFieldAndNormalJets D Q p s sc w z hz hf dd hp v norm vd
  have vs (i : Ix4) : ContDiffAt ℝ ∞ (fun y=>v y i) z :=
    c30rGraphGaugeIsSmoothInTheSameRegister W Q s l good F z fs phys.self_of_nhds.1 i
  obtain ⟨gS,_⟩:=c30rTrueSmoothRankAndNormal D Q p s sc w z wz hz hf hp v vs
  have gSmooth : ContDiffAt ℝ 2 g z := gS.of_le (by norm_num)
  have conn : MetricConnectionAt g z := c30rWrittenMetricC2CreatesItsConnection g z gSmooth neg.ne sym
  have stat:=c30rTrueFieldsStationaryAlongTheMeasuredClock D Q p s v w z hz vt
  have NS : DifferentiableAt ℝ N₄ z := by
    change DifferentiableAt ℝ (fun y=> -chartB g y (n y) Y) z
    apply DifferentiableAt.neg
    simp_rw [chartB_eval]
    exact DifferentiableAt.fun_sum (fun i _=>DifferentiableAt.fun_sum (fun j _=>
      (jet i j).mul (((axisRead i).differentiableAt.comp z nJ).mul_const (Y j))))
  have Adata := c30rTod5_same_shifted_Killing_field_with_the_two_physical_Maxwell_pairs_pays_the_entire_native_contact_differential
    g R₂ R₁ n z Y e X c k A₄ b₄ p₄ j₄ ε eps jet neg sym conn nJ unit stat AJ bJ pJ jJ alt₂ alt₁ ky
  have Nread : N₄ z=N x := Nat
  have N₁ : N₄ z≠0 := Nread.symm ▸ Np.ne'
  have symk (i j : Ix3) : k i j=k j i := congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A j i) kS
  have splitN : Y=N₄ z • n z+∑ i,X i • e i :=
    split.trans (congrArg (fun t : ℝ=>t • n z+∑ i,X i • e i) Nread.symm)
  have mcN : B+qRaw (p₄ z) (j₄ z) E₁ B₁=m₄ z • c := by
    change B+qRaw (p₁ x) (j₁ x) E₁ B₁=m₄ z • c
    exact mc.trans (congrArg (fun a : ℝ=>a • c) massAt.symm)
  have ArN : d₄ A₄=horizontalElectricDerivative (N₄ z) X E B :=
    Ar.trans (congrArg (fun t : ℝ=>horizontalElectricDerivative t X E B) Nread.symm)
  have BrN : d₄ b₄=horizontalMagneticDerivative (N₄ z) X E B :=
    Br.trans (congrArg (fun t : ℝ=>horizontalMagneticDerivative t X E B) Nread.symm)
  have PrN : d₄ p₄=horizontalElectricDerivative (N₄ z) X E₁ B₁ :=
    Pr.trans (congrArg (fun t : ℝ=>horizontalElectricDerivative t X E₁ B₁) Nread.symm)
  have JrN : d₄ j₄=horizontalMagneticDerivative (N₄ z) X E₁ B₁ :=
    Jr.trans (congrArg (fun t : ℝ=>horizontalMagneticDerivative t X E₁ B₁) Nread.symm)
  have DN (i j : Ix3) :
      chartB g z (chartCovariantVectorSlot g n z (e i)) (e j)=
        k i j+(N₄ z/2)*horizontalCurvatureMatrix c i j := by
    rw [Nread]
    simpa only [I, z, v, g, n, E₀, e, k, c, Ω, N] using (second i j)
  obtain ⟨massLaw,_,current,price⟩ := Adata oj ortho N₁ splitN mcN ArN BrN PrN JrN DN symk
  have m₄J : DifferentiableAt ℝ m₄ z := massD.congr_of_eventuallyEq massG
  have nd : DifferentiableAt ℝ N x := by
    have dG : DifferentiableAt ℝ G z := (c30rRealParameterFderivFormula D Q p z hz hf s sc).1
    have mG : MetricJetAt G z := fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp dG i) j
    have pf : DifferentiableAt ℝ slope z := (c30rPhysicalHeightHessianJet w z dd).1
    have pr := (c30rTrueSharpGraphPressureContinuousAt G slope z mG pf hp).eventually (Ioi_mem_nhds hp)
    have eq : ∀ᶠ y in 𝓝 z,N₄ y=c30rScaledPhysicalLapse s (c30rSourceL D Q p s y)
        (stationaryGraphPressure G slope y) := by
      filter_upwards [c30rWholeOriginalChamberNear D Q p z hz hf,pr,norm] with y h hx hn
      change -chartB (c30rSourceRankField D Q p s v) y
        (c30rTrueRankedNormal D Q p s v (c30rHeightSlope w) y)
        (Real.sqrt (1-s^2) • eAxis 0) =
        c30rScaledPhysicalLapse s (c30rSourceL D Q p s y)
          (stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) y)
      exact c30rMeasuredNativeRankLapse D Q p s sc v (c30rHeightSlope w) y h.1 h.2 hn hx
    have readBase (u : SpaceModel) : N u =
        c30rScaledPhysicalLapse s (c30rSourceL D Q p s (I u))
          (stationaryGraphPressure G slope (I u)) := by
      unfold N c30rOriginalMeasuredGraphLapse
      rfl
    have near : N₄∘I=ᶠ[𝓝 x]N := by
      filter_upwards [iD.continuousAt.tendsto.eventually eq] with u h
      change N₄ (I u)=N u
      exact h.trans (readBase u).symm
    have nativeSlope : DifferentiableAt ℝ (N₄∘I) x := NS.comp x iD
    exact nativeSlope.congr_of_eventuallyEq near.symm
  have dBasis (f : SpaceTimeModel→ℝ) :
      d₄ f=(Matrix.transpose C) *ᵥ (fun j=>fderiv ℝ f z (E₀ j)) := by
    funext i
    simp only [d₄,e,map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  have dm : d₄ m₄=d m := by
    rw [dBasis]
    have eq : (fun j=>fderiv ℝ m₄ z (E₀ j))=(fun j=>fderiv ℝ m x (endUnitAxis j)) := by
      funext j
      rw [massG.fderiv_eq]
      exact mCol j
    rw [eq] <;> rfl
  have dN : d₄ N₄=d N := by
    rw [dBasis,show (fun j=>fderiv ℝ N₄ z (E₀ j))=(fun j=>fderiv ℝ N x (endUnitAxis j)) from funext Ncol] <;> rfl
  have dq : d₄ q₄=d gap := by
    have Amb : d₄ q₄=(2*m₄ z) • d₄ m₄-(2*N₄ z) • d₄ N₄ := by
      funext i
      have Q' := ((m₄J.hasFDerivAt.pow 2).sub (NS.hasFDerivAt.pow 2)).fderiv
      change fderiv ℝ q₄ z=_ at Q'
      change fderiv ℝ q₄ z (e i)=_
      rw [Q']
      norm_num [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d₄] <;> ring
    have Base : d gap=(2*m x) • d m-(2*N x) • d N := by
      have q' := ((md.hasFDerivAt.pow 2).sub (nd.hasFDerivAt.pow 2)).fderiv
      have vec : (fun j=>fderiv ℝ gap x (endUnitAxis j))=
          (2*m x) • (fun j=>fderiv ℝ m x (endUnitAxis j))-
          (2*N x) • (fun j=>fderiv ℝ N x (endUnitAxis j)) := by
        funext j
        change fderiv ℝ gap x=_ at q'
        rw [q']
        norm_num [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
      change (Matrix.transpose C) *ᵥ (fun j=>fderiv ℝ gap x (endUnitAxis j))=_
      rw [vec,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul] <;> rfl
    rw [Amb,Base,dm,dN,massAt,Nread]
  have clockZero (U : Cov2) (book : C30RTod5TrueClosedChartTwoAt U z) :
      chartB U z Y (eAxis 0)=0 := by
    change chartB U z (a • eAxis 0) (eAxis 0)=0
    have alt := book.alternating (eAxis 0) (eAxis 0)
    have u0 : chartB U z (eAxis 0) (eAxis 0)=0 := by linarith only [alt]
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,u0,mul_zero]
  have restrict (f : SpaceTimeModel→ℝ) (fd : DifferentiableAt ℝ f z)
      (f0 : fderiv ℝ f z (eAxis 0)=0) : d₄ f=d (f∘I) := by
    rw [dBasis]
    have col (i : Ix3) : fderiv ℝ f z (E₀ i)=fderiv ℝ (f∘I) x (endUnitAxis i) := by
      have leg : ∃ κ:ℝ,E₀ i=fderiv ℝ I x (endUnitAxis i)+κ • eAxis 0 := by
        rw [c30rTrueTangentColumnOfHeight w x w₁ i]
        unfold E₀ c30rNativeHorizontalGraphColumn c30rNativeGaugeLift
        exact ⟨_,rfl⟩
      obtain ⟨κ,he⟩:=leg
      rw [fderiv_comp x fd iD,ContinuousLinearMap.comp_apply,he,map_add,map_smul,f0,smul_zero,add_zero]
    change (Matrix.transpose C) *ᵥ _=(Matrix.transpose C) *ᵥ (fun j=>fderiv ℝ (f∘I) x (endUnitAxis j))
    rw [funext col]
  have dp : d₄ p₄=d p₁ := restrict p₄ pJ ((clockRows (eAxis 0)).1.trans (clockZero R₁ r₁))
  have dj : d₄ j₄=d j₁ := restrict j₄ jJ ((clockRows (eAxis 0)).2.1.trans (clockZero I₁ i₁))
  have db : d₄ b₄=d b₂ := restrict b₄ bJ ((clockRows (eAxis 0)).2.2.2.trans (clockZero I₂ i₂))
  have Kobs : (fun i=>chartB g z (chartCovariantVectorSlot g n z (n z)) (e i))=C⁻¹ *ᵥ acc := by
    let acc₄ := chartCovariantVectorSlot g n z (n z)
    have normal := c30rOriginalUnitNormalKillsActualNormalDerivative g n z (n z) jet neg.ne sym nJ unit
    obtain ⟨perp,pair,_⟩:=c30rMeasuredRankTrueHorizontalFrame D Q p s sc v w x w₁ hz hf norm.self_of_nhds hp
    have rows (i j : Ix3) : (E₀ j) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
      let R : ℝ := c30rTrueLiftVerticalCoefficient D Q p s v w j z
      have read : E₀ j=eAxis j.succ+R • eAxis 0 :=
        c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w z j
      have rowEq := congrArg (fun u : SpaceTimeModel=>u i.succ) read
      have coord : (eAxis j.succ+R • eAxis 0) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
        change (if i.succ=j.succ then (1:ℝ) else 0)+R*(if i.succ=0 then 1 else 0)=_
        simp only [Fin.succ_inj,Fin.succ_ne_zero,ite_false,mul_zero,add_zero,Matrix.one_apply]
      exact rowEq.trans coord
    have q := c30rTod5_the_actual_acceleration_components_are_the_original_horizontal_tangent_coefficients g z
      (n z) acc₄ E₀ (h x) C a (N x) a0.ne' Np.ne' (by exact Nat) normal perp rows pair
      (c30rTrueHorizontalGramSymmetric D Q p s w x) c0 gram
    have q' := congrArg (fun u:V3=>C⁻¹ *ᵥ u) q
    simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul C c0,Matrix.one_mulVec] using q'
  have qAt : q₄ z=gap x := by
    change m₄ z^2-N₄ z^2=m x^2-N x^2
    rw [massAt,Nread]
  have sv (u v : V3) : C⁻¹ *ᵥ (C *ᵥ (u+v))=u+v := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul C c0,Matrix.one_mulVec]
  have Zread : Z x=(h x)⁻¹ *ᵥ (Ω x *ᵥ X₀ x) := rfl
  have Intr : actualHorizontalContactIntrinsicCurrent h N gap Z x=m x • (C *ᵥ (E+P))-N x • acc := by
    apply c30rTod5_the_same_oriented_gap_gradient_writes_the_exact_intrinsic_contact_current
      h x N gap m C (Ω x) (X₀ x) (C *ᵥ (E+P)) acc c c0 gram curv Z Zread
    have Cq := current
    change (2*N₄ z)⁻¹ • (d₄ q₄+(2*q₄ z) • cross3 X c)=
      m₄ z • (E+P)-N₄ z • (fun i=>chartB g z (chartCovariantVectorSlot g n z (n z)) (e i)) at Cq
    rw [Nread,massAt,qAt,dq,Kobs] at Cq
    simpa only [X,sv,actualHorizontal_axes_same_as_intrinsic] using Cq
  have r0 : m x+A₄ z=r x := by
    have e : m x=1-A₄ z-(p₁ x^2+j₁ x^2)/2 := massAt.symm
    change _=1-(p₁ x^2+j₁ x^2)/2
    linarith only [e]
  have finalPrice : (2*N x)⁻¹ • d gap=r x • E+(1+m x) • P+matrixAt k X+
      b₂ x • B+(N x/2-(m x)^2/N x) • cross3 X c := by
    change (2*N₄ z)⁻¹ • d₄ q₄=(m₄ z+A₄ z) • E+(1+m₄ z) • P+matrixAt k X+
      b₂ x • B+(N₄ z/2-(m₄ z)^2/N₄ z) • cross3 X c at price
    rwa [Nread,massAt,r0,dq] at price
  have len : sq3 X=2*m x*r x-(p₁ x^2+j₁ x^2)^2/4-b₂ x^2-gap x := by
    have old := normG.self_of_nhds
    have actual := c30rTod5_pair_same_physical_unit_clock_length g z (n z) Y e (N x) X split ortho
    have len' : A₄ z^2+b₂ x^2+p₁ x^2+j₁ x^2-1= -chartB g z Y Y := by
      rw [Complex.normSq_apply,Complex.normSq_apply] at old
      change A₄ z*A₄ z+b₂ x*b₂ x+(p₁ x*p₁ x+j₁ x*j₁ x)-1= -chartB g z Y Y at old
      linear_combination old
    rw [actual,show A₄ z=r x-m x by linarith only [r0]] at len'
    have dr : r x=1-(p₁ x^2+j₁ x^2)/2 := rfl
    change sq3 X=2*m x*r x-(p₁ x^2+j₁ x^2)^2/4-b₂ x^2-(m x^2-N x^2)
    rw [dr] at len' ⊢
    linear_combination len'
  change d₄ m₄=N₄ z • (E+P)-m₄ z • cross3 X c at massLaw
  rw [dm,massAt,Nread] at massLaw
  rw [dp] at Pr
  rw [dj] at Jr
  rw [db] at Br
  have pOnSlice : DifferentiableAt ℝ p₁ x := by
    change DifferentiableAt ℝ (p₄∘I) x
    exact pJ.comp x iD
  have jOnSlice : DifferentiableAt ℝ j₁ x := by
    change DifferentiableAt ℝ (j₄∘I) x
    exact jJ.comp x iD
  exact ⟨Np,mp,nd,md,pOnSlice,jOnSlice,mc,massLaw,Pr,Jr,Br,
    (dBasis p₄).symm.trans dp,(dBasis j₄).symm.trans dj,(dBasis b₄).symm.trans db,Intr,finalPrice,len⟩

#print axioms c30rTod5_the_true_original_height_and_same_two_physical_Maxwell_fields_pay_the_exact_native_gap_current_and_contact_rows
end
end EMClassification.Tod4
