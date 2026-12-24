import integration_tod3.SpinActualNativeArbitraryWeightedCurrent
import integration_tod3.PairedFluxLocalEnergy

/-! Pointwise C30R spin-energy and the paired subtraction in every
written true h-chart, with the true coordinate current and actual
orthonormal contractions. The earlier normal-chart requirement
has been eliminated rather than assumed at all truncation points. -/
namespace EMClassification.Tod3.SpinClifford
open Tod4 PairedGeometry SpinRegularization
open scoped ContDiff BigOperators
noncomputable section

def actualNativeFrameSpinEnergyCost (h : SpatialCov2) (z : SpaceModel→Spin)
    (τ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  let a := actualNativeRegSpinA z τ x
  let θ := actualNativeFrameTheta h z τ x
  let t := actualNativeFrameD h τ x
  let dz := actualNativeOrthoSpinFirst h z x
  a*(2*regularizedDefectSq θ (z x) dz+(4/3)*dot (t-(3*τ x) • θ) (t-(3*τ x) • θ))

def actualNativeFrameSpinEnergySource (h : SpatialCov2) (z : SpaceModel→Spin)
    (τ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  let a := actualNativeRegSpinA z τ x
  let t := actualNativeFrameD h τ x
  a*(2*sqSpin (actualNativeCovariantDirac h z x)+(4/3)*dot t t+
    actualNativeFullScalarCurvature h x/2*(τ x)^2)

theorem actual_native_arbitrary_chart_spin_energy
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (τ : SpaceModel→ℝ) (x : SpaceModel) (τd : DifferentiableAt ℝ τ x) (p : 0<τ x) :
    let f := actualNativeRegSpinF z τ
    let df := actualNativeFrameD h f x
    4*dot df df+actualNativeFullScalarCurvature h x/2*(f x)^2+
      actualNativeFrameSpinEnergyCost h z τ x=
      actualNativeFrameSpinEnergySource h z τ x+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x := by
  dsimp only
  let f := actualNativeRegSpinF z τ
  let df := actualNativeFrameD h f x
  let θ := actualNativeFrameTheta h z τ x
  let dt := actualNativeFrameD h τ x
  let dz := actualNativeOrthoSpinFirst h z x
  let R₂ := actualNativeFullScalarCurvature h x/2
  let div := actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x+
    2*actualHorizontalIntrinsicDivergence h (actualNativeSpinB h z) x
  have zd (a : Fin 2) := (Z a).differentiable (by simp) x
  have C := actual_native_frame_regularizer_gradient h z τ x zd τd p
  have W := actual_native_arbitrary_weighted_current_read h H sy po z Z τ x τd p
  have U := actual_native_arbitrary_unweighted_spin_energy h H sy po z Z x
  have D := actual_native_Dirac_reads_actual_orthonormal_first_jet h z x
  have E : R₂*sqSpin (z x)=2*(sqSpin (diracJet dz)-gradSquaredAt dz)+div := by
    rw [←D]
    change _=2*(sqSpin (actualNativeCovariantDirac h z x)-gradSquaredAt dz)+
      (actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x+
        2*actualHorizontalIntrinsicDivergence h (actualNativeSpinB h z) x)
    rw [←add_assoc]
    exact U
  have J := actual_regularizer_energy_from_real_Dirac_current
    (z x) dz (τ x) θ dt p R₂ div E C.1
  have B : dot df df=(f x)^2*dot θ θ := by
    have B₀ : df=f x • θ := C.2
    rw [B₀]
    unfold dot
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [B,←mul_assoc (4:ℝ) ((f x)^2) (dot θ θ)]
  rw [actualNativeFrameSpinEnergySource,W]
  change _=actualNativeRegSpinA z τ x*(2*sqSpin (actualNativeCovariantDirac h z x)+
      (4/3)*dot dt dt+R₂*(τ x)^2)+actualNativeRegSpinA z τ x*
      (div-2*dot θ (normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz))
  rw [D]
  exact J

theorem actual_native_arbitrary_chart_paired_subtraction
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (z w : SpaceModel→Spin)
    (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (hw : ∀ a,ContDiff ℝ ∞ (fun y=>w y a))
    (τ υ : SpaceModel→ℝ) (τd : DifferentiableAt ℝ τ x) (τp : 0<τ x)
    (υd : DifferentiableAt ℝ υ x) (υp : 0<υ x)
    (S : ActualPairSlot) (E X db dt : V3) (b divE divc divZ : ℝ)
    (mix : sq3 X+b^2=S.W₀)
    (db_eq : db=(-S.n) • S.magnetic-cross3 X E)
    (de : divE=dot3 S.c db) (dc : divc=0)
    (gauss : halfScalarCurvature S E X b divZ=actualNativeFullScalarCurvature h x/2) :
    let f := actualNativeRegSpinF z τ
    let g := actualNativeRegSpinF w υ
    let df := actualNativeFrameD h f x
    let dg := actualNativeFrameD h g x
    let dStar := divE-(dot3 db S.c+b*divc)/2
    Ractual S E X dt b (f x) (g x) df dg+
      actualNativeFrameSpinEnergyCost h z τ x+actualNativeFrameSpinEnergyCost h w υ x=
    actualNativeFrameSpinEnergySource h z τ x+actualNativeFrameSpinEnergySource h w υ x+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h w υ) x-
      switchedDivergence S E X dt df dg b (f x) (g x) dStar divZ := by
  dsimp only
  let f := actualNativeRegSpinF z τ
  let g := actualNativeRegSpinF w υ
  let df := actualNativeFrameD h f x
  let dg := actualNativeFrameD h g x
  let R := actualNativeFullScalarCurvature h x/2
  have u : 0≤sqSpin (z x) := by
    unfold sqSpin hRe
    nlinarith only [sq_nonneg (z x 0).re,sq_nonneg (z x 0).im,sq_nonneg (z x 1).re,sq_nonneg (z x 1).im]
  have fp : 0<f x := source_f_positive u τp
  have W : 0<(f x)^2+(g x)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos fp) (sq_nonneg _)
  have Z := actual_native_arbitrary_chart_spin_energy h H sy po z hz τ x τd τp
  have Y := actual_native_arbitrary_chart_spin_energy h H sy po w hw υ x υd υp
  change 4*dot df df+R*(f x)^2+actualNativeFrameSpinEnergyCost h z τ x=
    actualNativeFrameSpinEnergySource h z τ x+actualHorizontalIntrinsicDivergence h
      (actualNativeSpinEnergyCurrent h z τ) x at Z
  change 4*dot dg dg+R*(g x)^2+actualNativeFrameSpinEnergyCost h w υ x=
    actualNativeFrameSpinEnergySource h w υ x+actualHorizontalIntrinsicDivergence h
      (actualNativeSpinEnergyCurrent h w υ) x at Y
  have C := actual_scalar_local_identity S E X db dt df dg b (f x) (g x) divE divc divZ W mix db_eq de dc
  dsimp only at C
  rw [gauss] at C
  change 4*(dot df df+dot dg dg)+R*((f x)^2+(g x)^2)=_ at C
  rw [mul_add R] at C
  linarith only [Z,Y,C]

#print axioms actual_native_arbitrary_chart_spin_energy
#print axioms actual_native_arbitrary_chart_paired_subtraction
end
end EMClassification.Tod3.SpinClifford
