import integration_tod3.RecoveryActualConformalFlux
import integration_tod3.RecoveryActualDevelopingHessianOperator

/-! The C30R round branch can identify its actual flat cone directly.
The same unit parallel original gradient becomes an Euler field
for the conformal metric. In the genuine developing coordinates its
value is the position vector up to one additive center. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryLogVector (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  ((h x)⁻¹).mulVec (nativeSpinConformalLogDifferential ℓ x)

def actualRecoveryWrittenCovariant (h : SpatialCov2) (W : SpaceModel→Tangent)
    (x : SpaceModel) (i k : Ix3) : ℝ :=
  normCutSpatialPartial (fun y=>W y k) x i+∑ j : Ix3,actualNativeSpinGamma h i x k j*W x j

theorem actual_recovery_cone_same_unit_parallel_field
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (x : SpaceModel) (lp : 0<ℓ x)
    (ld : DifferentiableAt ℝ ℓ x)
    (hd : ∀ k j,DifferentiableAt ℝ (fun y=>h y k j) x)
    (sym : ∀ k j,h x k j=h x j k)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (unit : (∑ j : Ix3,nativeSpinConformalLogDifferential ℓ x j*actualRecoveryLogVector h ℓ x j)=1)
    (par : ∀ i k,actualRecoveryWrittenCovariant h (actualRecoveryLogVector h ℓ) x i k=0)
    (i k : Ix3) :
    actualRecoveryWrittenCovariant (nativeSpinConformalMetric h ℓ) (actualRecoveryLogVector h ℓ) x i k=
      (1:SpinRealMatrix) k i := by
  let e := nativeSpinConformalLogDifferential ℓ x
  let w := actualRecoveryLogVector h ℓ x
  let c := nativeSpinConformalMetric h ℓ
  have hw : (h x).mulVec w=e := by
    change (h x).mulVec (((h x)⁻¹).mulVec e)=e
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit _ sym pos),Matrix.one_mulVec]
  have A : ∑ j : Ix3,(1:SpinRealMatrix) k j*w j=w k := congrFun (Matrix.one_mulVec w) k
  have B : (∑ j : Ix3,h x i j*w j)=e i := congrFun hw i
  have C (j : Ix3) :
      actualNativeSpinGamma c i x k j*w j=
        actualNativeSpinGamma h i x k j*w j+
          e i*((1:SpinRealMatrix) k j*w j)+(1:SpinRealMatrix) k i*(e j*w j)-
          w k*(h x i j*w j) := by
    rw [actual_native_spin_conformal_Gamma h ℓ x lp ld hd sym pos i k j]
    change (_+e i*(1:SpinRealMatrix) k j+e j*(1:SpinRealMatrix) k i-w k*h x i j)*w j=_
    ring
  unfold actualRecoveryWrittenCovariant
  change normCutSpatialPartial (fun y=>actualRecoveryLogVector h ℓ y k) x i+
    (∑ j : Ix3,actualNativeSpinGamma c i x k j*w j)=_
  simp only [C,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,A,B]
  change normCutSpatialPartial (fun y=>actualRecoveryLogVector h ℓ y k) x i+
    ((∑ j : Ix3,actualNativeSpinGamma h i x k j*w j)+e i*w k+(1:SpinRealMatrix) k i*
      (∑ j : Ix3,e j*w j)-w k*e i)=_
  rw [show (∑ j : Ix3,e j*w j)=1 from unit,mul_one]
  have p := par i k
  unfold actualRecoveryWrittenCovariant at p
  change normCutSpatialPartial (fun y=>actualRecoveryLogVector h ℓ y k) x i+
    (∑ j : Ix3,actualNativeSpinGamma h i x k j*w j)=0 at p
  linarith only [p,mul_comm (e i) (w k)]

def actualRecoveryConeCenterVector (Y : SpaceModel→SpaceModel) (W : SpaceModel→Tangent)
    (x : SpaceModel) : SpaceModel := Y x-fderiv ℝ Y x (WithLp.toLp 2 (W x))

theorem actual_recovery_cone_center_vector_reads (Y : SpaceModel→SpaceModel) (W : SpaceModel→Tangent)
    (x : SpaceModel) (a : Ix3) :
    actualRecoveryConeCenterVector Y W x a =
      Y x a-∑ j : Ix3,fderiv ℝ Y x (endUnitAxis j) a*W x j := by
  let v := WithLp.toLp 2 (W x)
  let L := fderiv ℝ Y x
  have H := congrArg L (sum_smul_endUnitAxis v)
  rw [map_sum] at H
  simp only [map_smul] at H
  let R : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
  have HC := congrArg R H
  rw [map_sum] at HC
  simp only [map_smul,smul_eq_mul] at HC
  change (∑ j : Ix3,W x j*(L (endUnitAxis j)) a)=(L v) a at HC
  change actualRecoveryConeCenterVector Y W x a =
    Y x a-∑ j : Ix3,L (endUnitAxis j) a*W x j
  unfold actualRecoveryConeCenterVector
  change Y x a-(L v) a=_
  rw [←HC]
  exact congrArg (fun r : ℝ=>Y x a-r) (Finset.sum_congr rfl (fun j _=>mul_comm _ _))

theorem actual_recovery_cone_center_vector_gradient_zero
    (g : SpatialCov2) (Y : SpaceModel→SpaceModel) (W : SpaceModel→Tangent)
    (x : SpaceModel) (YC : ContDiffAt ℝ 2 Y x)
    (WC : ∀ j,DifferentiableAt ℝ (fun y=>W y j) x)
    (hess : ∀ a i j,normCutSpatialPartial (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x i=
      ∑ k : Ix3,(fderiv ℝ Y x (endUnitAxis k) a)*actualNativeSpinGamma g i x k j)
    (rad : ∀ i k,actualRecoveryWrittenCovariant g W x i k=(1:SpinRealMatrix) k i)
    (i a : Ix3) :
    normCutSpatialPartial (fun y=>actualRecoveryConeCenterVector Y W y a) x i=0 := by
  let P := fun j y=>fderiv ℝ Y y (endUnitAxis j) a
  let Y₀ := fun y=>Y y a
  let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
  have Yd : DifferentiableAt ℝ Y₀ x := L.differentiableAt.comp x (YC.differentiableAt (by norm_num))
  have yr : normCutSpatialPartial Y₀ x i=P i x := by
    have H := (L.hasFDerivAt.comp x (YC.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ Y₀ x=_ at H
    rw [normCutSpatialPartial,H]
    rfl
  have pD (j : Ix3) : DifferentiableAt ℝ (P j) x := by
    let LJ := L.comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis j))
    exact LJ.differentiableAt.comp x ((YC.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  have fr (j : Ix3) : normCutSpatialPartial (P j) x i=
      ∑ k : Ix3,P k x*actualNativeSpinGamma g i x k j := hess a i j
  have dP : ∀ j,DifferentiableAt ℝ (fun y=>P j y*W y j) x := fun j=>(pD j).mul (WC j)
  have sumP := (DifferentiableAt.fun_sum (fun j (_ : j∈Finset.univ)=>dP j) :
    DifferentiableAt ℝ (fun y=>∑ j : Ix3,P j y*W y j) x)
  have E : (fun y=>actualRecoveryConeCenterVector Y W y a)=
      (fun y=>Y₀ y-∑ j : Ix3,P j y*W y j) :=
    funext (fun y=>actual_recovery_cone_center_vector_reads Y W y a)
  rw [E,normCutSpatialPartial,fderiv_fun_sub Yd sumP,sub_apply,
    fderiv_fun_sum (fun j _=>dP j),_root_.sum_apply]
  change normCutSpatialPartial Y₀ x i-(∑ j : Ix3,normCutSpatialPartial (fun y=>P j y*W y j) x i)=0
  rw [yr]
  have S (j : Ix3) :
      normCutSpatialPartial (fun y=>P j y*W y j) x i=
        (∑ k : Ix3,P k x*actualNativeSpinGamma g i x k j)*W x j+
          P j x*normCutSpatialPartial (fun y=>W y j) x i := by
    rw [actual_native_spin_scalar_axis_mul (P j) (fun y=>W y j) x i (pD j) (WC j),fr j]
  simp only [S,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun j k=>P k x*actualNativeSpinGamma g i x k j*W x j)]
  have br (k : Ix3) :
      (∑ j : Ix3,P k x*actualNativeSpinGamma g i x k j*W x j)+
        P k x*normCutSpatialPartial (fun y=>W y k) x i=
      P k x*(1:SpinRealMatrix) k i := by
    have e := congrArg (fun r : ℝ=>P k x*r) (rad i k)
    unfold actualRecoveryWrittenCovariant at e
    rw [mul_add,Finset.mul_sum] at e
    simpa only [mul_assoc,add_comm] using e
  rw [←Finset.sum_add_distrib]
  simp only [br]
  have one (k : Ix3) : (1:SpinRealMatrix) k i=(if k=i then 1 else 0) := Matrix.one_apply
  simp [one,mul_ite]

#print axioms actual_recovery_cone_same_unit_parallel_field
#print axioms actual_recovery_cone_center_vector_gradient_zero
end
end EMClassification.Tod3.Recovery
