import integration_tod3.SpinActualNativeNormalSpinEnergy
import integration_tod3.PairedFluxLocalEnergy

/-! C30R equations (scalar-energy) and (spin-energy) subtracted on the
same normal h chart. The paired scalar test functions are exactly
the two spinors' own regularized norms, not separately supplied
functions or first jets. -/
namespace EMClassification.Tod3.SpinClifford
open Tod4 PairedGeometry SpinRegularization
open scoped ContDiff BigOperators
noncomputable section

def actualNativeScalarAxisDifferential (p : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  fun i=>normCutSpatialPartial p x i

def actualNativeSpinEnergyCost (h : SpatialCov2) (z : SpaceModel→Spin)
    (τ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  let a := actualNativeRegSpinA z τ x
  let θ := actualNativeRegSpinTheta z τ x
  let t := actualNativeScalarAxisDifferential τ x
  let dz := fun i=>actualNativeSpinCov h i z x
  a*(2*regularizedDefectSq θ (z x) dz+(4/3)*dot (t-(3*τ x) • θ) (t-(3*τ x) • θ))

def actualNativeSpinEnergySource (h : SpatialCov2) (z : SpaceModel→Spin)
    (τ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  let a := actualNativeRegSpinA z τ x
  let t := actualNativeScalarAxisDifferential τ x
  a*(2*sqSpin (actualNativeCovariantDirac h z x)+(4/3)*dot t t+
    actualHorizontalIntrinsicScalar h x/2*(τ x)^2)

theorem actualNative_spin_scalar_paired_same_chart
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z w : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (hw : ∀ a,ContDiff ℝ ∞ (fun y=>w y a))
    (τ υ : SpaceModel→ℝ) (τd : DifferentiableAt ℝ τ x) (τp : 0<τ x)
    (υd : DifferentiableAt ℝ υ x) (υp : 0<υ x)
    (S : ActualPairSlot) (E X db dt : V3) (b divE divc divZ : ℝ)
    (mix : sq3 X+b^2=S.W₀)
    (db_eq : db=(-S.n) • S.magnetic-cross3 X E)
    (de : divE=dot3 S.c db) (dc : divc=0)
    (gauss : halfScalarCurvature S E X b divZ=actualHorizontalIntrinsicScalar h x/2) :
    let f := actualNativeRegSpinF z τ
    let g := actualNativeRegSpinF w υ
    let df := actualNativeScalarAxisDifferential f x
    let dg := actualNativeScalarAxisDifferential g x
    let dStar := divE-(dot3 db S.c+b*divc)/2
    Ractual S E X dt b (f x) (g x) df dg+
      actualNativeSpinEnergyCost h z τ x+actualNativeSpinEnergyCost h w υ x=
    actualNativeSpinEnergySource h z τ x+actualNativeSpinEnergySource h w υ x+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h w υ) x-
      switchedDivergence S E X dt df dg b (f x) (g x) dStar divZ := by
  dsimp only
  let f := actualNativeRegSpinF z τ
  let g := actualNativeRegSpinF w υ
  let df := actualNativeScalarAxisDifferential f x
  let dg := actualNativeScalarAxisDifferential g x
  let R := actualHorizontalIntrinsicScalar h x/2
  have z₀ : 0≤sqSpin (z x) := by
    unfold sqSpin hRe
    nlinarith only [sq_nonneg (z x 0).re,sq_nonneg (z x 0).im,sq_nonneg (z x 1).re,sq_nonneg (z x 1).im]
  have f₀ : 0<f x := source_f_positive z₀ τp
  have W : 0<(f x)^2+(g x)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos f₀) (sq_nonneg _)
  have Z := actual_native_normal_spin_energy h H sym pos x value normal z hz τ τd τp
  have Y := actual_native_normal_spin_energy h H sym pos x value normal w hw υ υd υp
  change 4*dot df df+R*(f x)^2+actualNativeSpinEnergyCost h z τ x=
    actualNativeSpinEnergySource h z τ x+actualHorizontalIntrinsicDivergence h
      (actualNativeSpinEnergyCurrent h z τ) x at Z
  change 4*dot dg dg+R*(g x)^2+actualNativeSpinEnergyCost h w υ x=
    actualNativeSpinEnergySource h w υ x+actualHorizontalIntrinsicDivergence h
      (actualNativeSpinEnergyCurrent h w υ) x at Y
  have C := actual_scalar_local_identity S E X db dt df dg b (f x) (g x) divE divc divZ W mix db_eq de dc
  dsimp only at C
  rw [gauss] at C
  change 4*(dot df df+dot dg dg)+R*((f x)^2+(g x)^2)=_ at C
  rw [mul_add R] at C
  linarith only [Z,Y,C]

#print axioms actualNative_spin_scalar_paired_same_chart
end
end EMClassification.Tod3.SpinClifford
