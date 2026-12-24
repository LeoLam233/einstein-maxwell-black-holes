import integration_tod3.RecoveryActualNormalConformalRicciAlgebra
import integration_tod3.RecoveryActualEqualityHarmonicWrittenSameE

/-! True normal-coordinate jets for the C30R conformal Ricci
identity. These use the original physical h and the same u,
not a prescribed connection or independent Hessian. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13700000

def actualRecoveryHessianAxes (u : SpaceModel→ℝ) (x : SpaceModel) : SpinRealMatrix :=
  fun i j=>normCutSpatialPartial (fun y=>actualRecoveryLogDifferentialAxis u y j) x i

theorem actual_original_h_inverse_normal_first_jet
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) (d a b : Ix3) :
    normCutSpatialPartial (fun y=>((h y)⁻¹) a b) x d=0 := by
  have P : matrixChartPartial h x d=0 := by
    ext i j
    exact h0 d i j
  have D := actual_matrixChartPartial_inv h x d
    (fun a b=>((hs a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    (fun a b=>((actual_native_spin_inverse_h_smooth Ω h hs sy po a b).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp))
    ((O.eventually_mem hx).mono fun y hy=>actual_native_spin_h_det_unit (h y) (sy y hy) (po y hy))
  rw [P,mul_zero,zero_mul,neg_zero] at D
  exact congrFun (congrFun D a) b

theorem actual_original_h_raised_gradient_normal_first_jet
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (us : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) (d k : Ix3) :
    normCutSpatialPartial (fun y=>((h y)⁻¹).mulVec (actualRecoveryLogDifferentialAxis u y) k) x d=
      actualRecoveryHessianAxes u x d k := by
  let A : Ix3→SpaceModel→ℝ := fun j y=>((h y)⁻¹) k j
  let b : Ix3→SpaceModel→ℝ := fun j y=>actualRecoveryLogDifferentialAxis u y j
  have Ad (j : Ix3) : DifferentiableAt ℝ (A j) x :=
    ((actual_native_spin_inverse_h_smooth Ω h hs sy po k j).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have bd (j : Ix3) : DifferentiableAt ℝ (b j) x :=
    ((actual_normCutSpatialPartial_smoothCoefficients u Ω O us j).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have sd (j : Ix3) := actual_written_partial_mul (A j) (b j) x d (Ad j) (bd j)
  have A0 (j : Ix3) : normCutSpatialPartial (A j) x d=0 :=
    actual_original_h_inverse_normal_first_jet Ω O h hs sy po x hx h0 d k j
  have A1 (j : Ix3) : A j x=(1:SpinRealMatrix) k j := by
    dsimp only [A]
    have H : (1:SpinRealMatrix)⁻¹=1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    rw [h1,H]
  change normCutSpatialPartial (fun y=>∑ j,A j y*b j y) x d=_
  calc
    _=∑ j,normCutSpatialPartial (fun y=>A j y*b j y) x d :=
      actual_partial_fun_sum (fun j y=>A j y*b j y) x d
        (fun j=>show DifferentiableAt ℝ (fun y=>A j y*b j y) x from (Ad j).mul (bd j))
    _=((1:SpinRealMatrix).mulVec (actualRecoveryHessianAxes u x d)) k := by
      change _=∑ j,(1:SpinRealMatrix) k j*normCutSpatialPartial (b j) x d
      simp_rw [sd,A0,A1,zero_mul,zero_add]
    _=_ := by rw [Matrix.one_mulVec]

theorem actual_original_conformal_DGamma_normal_same_hessian
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (us : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) (d i : Ix3) :
    actualNativeSpinPartialMatrix (actualRecoveryConformalGammaDifference h u i) d x=
      actualRecoveryConformalNormalDelta (actualRecoveryHessianAxes u x d) i := by
  ext k j
  let e (m : Ix3) := fun y=>actualRecoveryLogDifferentialAxis u y m
  let v := fun y=>((h y)⁻¹).mulVec (actualRecoveryLogDifferentialAxis u y) k
  let g := fun y=>h y i j
  let a := fun y=>e i y*(1:SpinRealMatrix) k j
  let b := fun y=>e j y*(1:SpinRealMatrix) k i
  have ed (m : Ix3) : DifferentiableAt ℝ (e m) x :=
    ((actual_normCutSpatialPartial_smoothCoefficients u Ω O us m).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have vd : DifferentiableAt ℝ v x := by
    change DifferentiableAt ℝ (fun y=>∑ m,((h y)⁻¹) k m*e m y) x
    exact (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun m _=>
      (((actual_native_spin_inverse_h_smooth Ω h hs sy po k m).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul (ed m).hasFDerivAt)).differentiableAt
  have gd : DifferentiableAt ℝ g x :=
    ((hs i j).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have dp (m : Ix3) (c : ℝ) :
      normCutSpatialPartial (fun y=>e m y*c) x d=actualRecoveryHessianAxes u x d m*c := by
    rw [actual_written_partial_mul (e m) (fun _=>c) x d (ed m) (differentiableAt_const c)]
    simp [normCutSpatialPartial,actualRecoveryHessianAxes,e]
  have dg := actual_written_partial_mul v g x d vd gd
  have hz : normCutSpatialPartial g x d=0 := h0 d i j
  have gh : g x=(1:SpinRealMatrix) i j := by simp only [g,h1]
  have dv := actual_original_h_raised_gradient_normal_first_jet Ω O h u hs us sy po x hx h1 h0 d k
  change normCutSpatialPartial (fun y=>a y+b y-v y*g y) x d=_
  rw [show normCutSpatialPartial (fun y=>a y+b y-v y*g y) x d=
        normCutSpatialPartial (fun y=>a y+b y) x d-normCutSpatialPartial (fun y=>v y*g y) x d by
    unfold normCutSpatialPartial
    have E := ((((ed i).mul_const ((1:SpinRealMatrix) k j)).add
      ((ed j).mul_const ((1:SpinRealMatrix) k i))).hasFDerivAt.sub (vd.mul gd).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>a y+b y-v y*g y) x=
      fderiv ℝ (fun y=>a y+b y) x-fderiv ℝ (fun y=>v y*g y) x at E
    rw [E]
    rfl]
  rw [actual_written_partial_add a b x d ((ed i).mul_const _) ((ed j).mul_const _),
    show normCutSpatialPartial a x d=_ from dp i _,show normCutSpatialPartial b x d=_ from dp j _,
    dg,hz,gh,show normCutSpatialPartial v x d=_ from dv,mul_zero,add_zero]
  rfl

#print axioms actual_original_h_inverse_normal_first_jet
#print axioms actual_original_h_raised_gradient_normal_first_jet
#print axioms actual_original_conformal_DGamma_normal_same_hessian
end
end EMClassification.Tod3.Recovery