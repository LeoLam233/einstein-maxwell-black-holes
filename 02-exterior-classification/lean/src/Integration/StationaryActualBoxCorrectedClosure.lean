import integration_tod3.StationaryActualBoxCorrectedRead

/-! Read the original corrected Maxwell/Komar identity at genuine
old chart germs and transport the two homogeneous Maxwell rows to
the complex corrected field in the same affine-time box. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

theorem actual_oldCorrected_slot_jet (K F G : Cov2) (a b : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hK : MetricJetAt K x) (hF : MetricJetAt F x) (hG : MetricJetAt G x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    MetricJetAt (Tod4.correctedByTwo K (Tod4.scalarCov2 a F) (Tod4.scalarCov2 b G)) x := by
  intro i j
  exact (hK i j).sub (((ha.mul (hF i j)).add (hb.mul (hG i j))).const_mul 2)

theorem actual_oldCorrected_slot_alt (K F G : Cov2) (a b : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hK : (K x).transpose= -K x) (hF : (F x).transpose= -F x) (hG : (G x).transpose= -G x) :
    (Tod4.correctedByTwo K (Tod4.scalarCov2 a F) (Tod4.scalarCov2 b G) x).transpose=
      -Tod4.correctedByTwo K (Tod4.scalarCov2 a F) (Tod4.scalarCov2 b G) x := by
  ext i j
  have k : K x j i= -K x i j := congrArg (fun D : Mat=>D i j) hK
  have f : F x j i= -F x i j := congrArg (fun D : Mat=>D i j) hF
  have g : G x j i= -G x i j := congrArg (fun D : Mat=>D i j) hG
  change K x j i-2*(a x*F x j i+b x*G x j i)= -(K x i j-2*(a x*F x i j+b x*G x i j))
  rw [k,f,g]
  ring

set_option maxHeartbeats 980000 in
theorem actual_oldCorrected_pair_production
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M→ℝ) (p : M) (x : SpaceTimeModel) (hx : x∈(extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm x∈H.outside)
    (ha : HasMFDerivAt STModel RModel a ((extChartAt STModel p).symm x)
      (H.F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x))))
    (hb : HasMFDerivAt STModel RModel b ((extChartAt STModel p).symm x)
      (Tod4.actualOrientedDual o H.g H.F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x)))) :
    let A := actualOldCorrectedRe H o a b p
    let B := actualOldCorrectedIm H o a b p
    (MetricJetAt A x ∧ (A x).transpose= -A x ∧ ∀ i j k,exteriorDerivative A x i j k=0) ∧
    (MetricJetAt B x ∧ (B x).transpose= -B x ∧ ∀ i j k,exteriorDerivative B x i j k=0) := by
  let e := extChartAt STModel p
  let F := coordTensor H.F p
  let D := Tod4.actualOrientedDual o H.g H.F
  let G := coordTensor D p
  let K := Tod4.writtenKillingTwo (coordTensor H.g p) (Tod4.writtenGenerator H.flow p)
  let J := actualOriginalKillingTensor H
  let Y := Tod4.actualOrientedDual o H.g J
  let L := coordTensor Y p
  have dF := actualMetricJetAt H.F H.F_smooth p x hx
  have dG := Tod4.actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth
    H.F_smooth H.lorentz p x hx hd
  have dK := Tod4.actualOriginalKillingTwo_metricJet H p x hx
  have dJ : MetricJetAt (coordTensor J p) x := by
    intro i j
    have ev : ∀ᶠ y in 𝓝 x,y∈e.target := (isOpen_extChartAt_target p).mem_nhds hx
    have eK : (fun y=>coordTensor J p y i j)=ᶠ[𝓝 x] (fun y=>K y i j) :=
      ev.mono
        (fun y hy=>Tod4.actualKillingTwo_is_exteriorOne H p y hy i j)
    exact (dK i j).congr_of_eventuallyEq eK
  have dL := Tod4.actualOrientedDual_of_actualJet H.actualOutside_isOpen o H.g J H.g_smooth
    H.lorentz p x hx hd dJ
  have dA := (Tod4.actualOriginalPrimitive_chartDerivative H H.F a p x hx ha).differentiableAt
  have dB := (Tod4.actualOriginalPrimitive_chartDerivative H D b p x hx hb).differentiableAt
  have kAlt : (K x).transpose= -K x := by
    ext i j
    change K x j i= -K x i j
    unfold K Tod4.writtenKillingTwo Tod4.dOne
    ring
  have fAlt := original_written_alternating H.F H.F_alt p x
  have gAlt := original_written_alternating D (Tod4.actualOrientedDual_isAlternating o H.g H.F) p x
  have lAlt := original_written_alternating Y (Tod4.actualOrientedDual_isAlternating o H.g J) p x
  refine ⟨⟨actual_oldCorrected_slot_jet K F G _ _ x dK dF dG dA dB,
    actual_oldCorrected_slot_alt K F G _ _ x kAlt fAlt gAlt,?_⟩,
    ⟨actual_oldCorrected_slot_jet L G F _ _ x dL dG dF dA dB.neg,
    actual_oldCorrected_slot_alt L G F _ _ x lAlt gAlt fAlt,?_⟩⟩
  · intro i j k
    exact (Tod4.actualOriginalCorrectedKilling_closed H o a b p x hx hd ha hb i j k).1
  · intro i j k
    exact (Tod4.actualOriginalCorrectedKilling_closed H o a b p x hx hd ha hb i j k).2

theorem actual_closed_pull_coordinate_germ
    (A B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (fC : ContDiffAt ℝ 2 f x) (hD : MetricJetAt B (f x))
    (alt : (B (f x)).transpose= -B (f x))
    (loc : ∀ᶠ y in 𝓝 x,A y=actualCoordinatePull f B y)
    (closed : ∀ i j k,exteriorDerivative B (f x) i j k=0) (i j k : Ix4) :
    exteriorDerivative A x i j k=0 := by
  have D (a b d : Ix4) : chartPartial (fun y=>A y a b) x d=
      chartPartial (fun y=>actualCoordinatePull f B y a b) x d := by
    have Eq : (fun y=>A y a b)=ᶠ[𝓝 x] (fun y=>actualCoordinatePull f B y a b) :=
      loc.mono (fun y hy=>congrArg (fun M : Mat=>M a b) hy)
    unfold chartPartial
    rw [Eq.fderiv_eq]
  have Q : exteriorDerivative A x i j k=exteriorDerivative (actualCoordinatePull f B) x i j k := by
    unfold exteriorDerivative
    rw [D,D,D]
  rw [Q,actual_coordinate_exteriorDerivative_pull B f x fC hD alt]
  simp only [coordinatePullThree,closed,mul_zero,Finset.sum_const_zero]

theorem ActualAffinePhysicalBox.originalCorrected_closed (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (Tod4.actualOrientedDual o H.g H.F x (H.T x)))
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    dTwo (dChartTwo (W.originalCorrected a b) x)=0 := by
  have dx := W.chart_original_domain hx
  have pk := actual_oldCorrected_pair_production H o a b p.val (W.coordinates x) dx.1 dx.2
    (ha _ dx.2) (hb _ dx.2)
  have hPhi := (W.originalPhi_connected o orient a b ha hb).1
  have loc : ∀ᶠ y in 𝓝 x,y∈W.dom := W.dom_open.mem_nhds hx
  have fc : ContDiffAt ℝ 2 W.coordinates x := ((W.coordinates_smooth x hx).contDiffAt loc).of_le (by simp)
  refine actual_closed_of_real_imaginary_closed (W.originalCorrected a b) x
    (fun i j=>((W.originalCorrected_smooth a b hPhi i j x hx).contDiffAt loc).differentiableAt (by simp))
    ?_ ?_
  · have e : ∀ᶠ y in 𝓝 x,readRealTwo (W.originalCorrected a b) y=
        actualCoordinatePull W.coordinates (actualOldCorrectedRe H o a b p.val) y :=
      loc.mono (fun y hy=>by ext i j; exact (W.originalCorrected_reads_old o orient a b y hy i j).1)
    exact actual_closed_pull_coordinate_germ _ _ _ _ fc pk.1.1 pk.1.2.1 e pk.1.2.2
  · have e : ∀ᶠ y in 𝓝 x,readImagTwo (W.originalCorrected a b) y=
        actualCoordinatePull W.coordinates (actualOldCorrectedIm H o a b p.val) y :=
      loc.mono (fun y hy=>by ext i j; exact (W.originalCorrected_reads_old o orient a b y hy i j).2)
    exact actual_closed_pull_coordinate_germ _ _ _ _ fc pk.2.1 pk.2.2.1 e pk.2.2.2

#print axioms actual_oldCorrected_pair_production
#print axioms actual_closed_pull_coordinate_germ
#print axioms ActualAffinePhysicalBox.originalCorrected_closed
end
end EMClassification.Tod3.ChartCovariance

