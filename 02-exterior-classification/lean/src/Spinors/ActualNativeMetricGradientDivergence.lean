import integration_tod3.SpinActualNativeSpinEnergyCurrent

/-! The divergence of the genuine h-raising of a one-form agrees
with the genuine inverse-metric trace of its covariant derivative
in any physical chart. This removes the earlier normal-only
restriction on the norm-gradient half of the spin energy. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeRaiseCovector (h : SpatialCov2) (p : SpaceModel→Tangent)
    (x : SpaceModel) : Tangent := ((h x)⁻¹).mulVec (p x)

def actualNativeCovectorDerivative (h : SpatialCov2) (p : SpaceModel→Tangent)
    (x : SpaceModel) (i j : Ix3) : ℝ :=
  normCutSpatialPartial (fun y=>p y j) x i-
    ∑ k : Ix3,actualNativeSpinGamma h i x k j*p x k

theorem actual_native_spin_inverse_metric_compatibility
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (i : Ix3) :
    actualNativeSpinPartialMatrix (fun y=>(h y)⁻¹) i x=
      -(actualNativeSpinGamma h i x*(h x)⁻¹)-(h x)⁻¹*(actualNativeSpinGamma h i x).transpose := by
  let K := fun y=>(h y)⁻¹
  let Γ := actualNativeSpinGamma h i x
  let D := actualNativeSpinPartialMatrix K i x
  let E := actualNativeSpinPartialMatrix h i x
  have hd (a b : Ix3) := (H a b).differentiable (by simp) x
  have kd (a b : Ix3) : DifferentiableAt ℝ (fun y=>K y a b) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h (fun a b=>(H a b).contDiffOn)
      (fun y _=>sy y) (fun y _=>po y) a b)).differentiable (by simp) x
  have u (y : SpaceModel) := actual_native_spin_h_det_unit (h y) (sy y) (po y)
  have Kh (y : SpaceModel) : K y*h y=1 := Matrix.nonsing_inv_mul _ (u y)
  have hK : h x*K x=1 := Matrix.mul_nonsing_inv _ (u x)
  have G := actual_native_spin_PartialMatrix_germ (x := x) (Filter.Eventually.of_forall Kh) i
  rw [actual_native_spin_PartialMatrix_mul K h i x kd hd,actual_native_spin_PartialMatrix_const] at G
  have Q : D*h x= -(K x*E) := eq_neg_of_add_eq_zero_left G
  have M : E=Γ.transpose*h x+h x*Γ :=
    actual_native_spin_metric_compatible h i x (u x)
      (Filter.Eventually.of_forall (fun y=>Matrix.ext (fun a b=>sy y b a)))
  have U : D= -(K x*E)*K x := by
    calc
      _=(D*h x)*K x := by rw [Matrix.mul_assoc,hK,Matrix.mul_one]
      _=_ := by rw [Q]
  have V₁ : K x*(Γ.transpose*h x)*K x=K x*Γ.transpose := by
    calc
      _=(K x*Γ.transpose)*(h x*K x) := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hK,Matrix.mul_one]
  have V₂ : K x*(h x*Γ)*K x=Γ*K x := by
    rw [←Matrix.mul_assoc (K x),Kh x,Matrix.one_mul]
  change D= -(Γ*K x)-K x*Γ.transpose
  rw [U,M,Matrix.mul_add,Matrix.neg_mul,Matrix.add_mul,V₁,V₂]
  abel

theorem actual_native_raise_covector_divergence_trace
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (p : SpaceModel→Tangent) (x : SpaceModel)
    (pd : ∀ j,DifferentiableAt ℝ (fun y=>p y j) x) :
    actualHorizontalIntrinsicDivergence h (actualNativeRaiseCovector h p) x=
      ∑ i : Ix3,∑ j : Ix3,((h x)⁻¹) i j*actualNativeCovectorDerivative h p x i j := by
  let K := fun y=>(h y)⁻¹
  let Γ := fun i=>actualNativeSpinGamma h i x
  let W := actualNativeRaiseCovector h p
  let q := fun i j=>normCutSpatialPartial (fun y=>p y j) x i
  have kd (a b : Ix3) : DifferentiableAt ℝ (fun y=>K y a b) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h (fun a b=>(H a b).contDiffOn)
      (fun y _=>sy y) (fun y _=>po y) a b)).differentiable (by simp) x
  have w (y : SpaceModel) (i : Ix3) : W y i=∑ j : Ix3,K y i j*p y j := rfl
  have J (i j : Ix3) : normCutSpatialPartial (fun y=>K y i j) x i=
      -(Γ i*K x) i j-(K x*(Γ i).transpose) i j := by
    have C := congrArg (fun M : SpinRealMatrix=>M i j)
      (actual_native_spin_inverse_metric_compatibility h H sy po x i)
    exact C
  have d (i : Ix3) : normCutSpatialPartial (fun y=>W y i) x i=
      ∑ j : Ix3, ((-(Γ i*K x) i j-(K x*(Γ i).transpose) i j)*p x j+K x i j*q i j) := by
    let b (j : Ix3) (y : SpaceModel) := K y i j*p y j
    have row : (fun y=>W y i)=(fun y=>∑ j : Ix3,b j y) := funext (fun y=>w y i)
    have bd (j : Ix3) : DifferentiableAt ℝ (b j) x := (kd i j).mul (pd j)
    have D : fderiv ℝ (fun y=>∑ j : Ix3,b j y) x=∑ j : Ix3,fderiv ℝ (b j) x :=
      fderiv_fun_sum (fun j _=>bd j)
    rw [row,normCutSpatialPartial,D,_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have Q := actual_native_spin_scalar_axis_mul (fun y=>K y i j) (fun y=>p y j) x i (kd i j) (pd j)
    change fderiv ℝ (fun y=>K y i j*p y j) x (endUnitAxis i)=
      normCutSpatialPartial (fun y=>K y i j) x i*p x j+K x i j*q i j at Q
    rw [Q,J]
  unfold actualHorizontalIntrinsicDivergence actualNativeCovectorDerivative
  change (∑ i : Ix3,(normCutSpatialPartial (fun y=>W y i) x i+
      ∑ k : Ix3,Γ i i k*W x k))=
    ∑ i : Ix3,∑ j : Ix3,K x i j*(q i j-∑ k : Ix3,Γ i k j*p x k)
  apply Finset.sum_congr rfl
  intro i _
  rw [d]
  simp_rw [w,Matrix.mul_apply,Matrix.transpose_apply]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

#print axioms actual_native_spin_inverse_metric_compatibility
#print axioms actual_native_raise_covector_divergence_trace
end
end EMClassification.Tod3.SpinClifford
