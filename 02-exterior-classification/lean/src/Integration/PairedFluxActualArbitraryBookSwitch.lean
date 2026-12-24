import integration_tod3.PairedFluxActualNativeBookDensity
import integration_tod3.PairedFluxActualPhysicalWeakStokes
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent

/-! The book's switched flux in an arbitrary actual spatial chart.
The differentiations are true chart differentials, the pointwise
completion of squares uses the same chart's actual orthonormal
frame, and the vector fields are pushed back by that frame. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_native_coordinate_dot_reads_orthonormal_pair
    (h : SpatialCov2) (x : SpaceModel) (a w : Tangent) :
    dot a ((actualSpinFrame (h x)).mulVec w)=dot (actualNativeFrameCovector h x a) w := by
  rw [actual_native_frame_covector_dot_pull,actual_native_spin_dot_as_sum]

theorem actual_native_arbitrary_paired_switch_density_is_book
    (h : SpatialCov2) (x : SpaceModel)
    (v w t : SpaceModel→ℝ) (vD : DifferentiableAt ℝ v x)
    (wD : DifferentiableAt ℝ w x) (tD : DifferentiableAt ℝ t x)
    (e Z : SpaceModel→Tangent) (eD : ∀ i,DifferentiableAt ℝ (fun y=>e y i) x)
    (ZD : ∀ i,DifferentiableAt ℝ (fun y=>Z y i) x)
    (S : ActualPairSlot) (E X : V3) (b : ℝ)
    (teq : t x=S.t)
    (eeq : e x=(actualSpinFrame (h x)).mulVec (EStar S E b))
    (Zeq : Z x=(actualSpinFrame (h x)).mulVec (cross3 X S.c)) :
    actualNativeSwitchIntrinsicDensity h (actualPairedSwitchA v w) (actualPairedSwitchB v w t)
      (fun y=>(2:ℝ) • e y) (fun y=>(-actualPairedSwitchW v w y) • Z y) x=
      switchedDivergence S E X (actualNativeFrameD h t x) (actualNativeFrameD h v x)
        (actualNativeFrameD h w x) b (v x) (w x)
        (actualHorizontalIntrinsicDivergence h e x) (actualHorizontalIntrinsicDivergence h Z x) := by
  let Q := actualPairedSwitchW v w
  let A := actualPairedSwitchA v w
  let B := actualPairedSwitchB v w t
  let d := fun u=>actualNativeScalarAxisDifferential u x
  let Eₕ := actualNativeFrameCovector h x
  let L := (actualSpinFrame (h x)).transpose
  let e' := fun y=>(2:ℝ) • e y
  let Z' := fun y=>(-Q y) • Z y
  have qD : DifferentiableAt ℝ Q x := (vD.pow 2).add (wD.pow 2)
  have fv : DifferentiableAt ℝ (fun y=>v y^2) x := vD.pow 2
  have fw : DifferentiableAt ℝ (fun y=>w y^2) x := wD.pow 2
  have q' : d Q=(2*v x) • d v+(2*w x) • d w := by
    funext i
    change normCutSpatialPartial (fun y=>v y^2+w y^2) x i=_
    rw [actual_native_scalar_axis_add i fv fw,
      actual_native_scalar_axis_square i vD,actual_native_scalar_axis_square i wD]
    rfl
  have a' : d A=(2*v x) • d v-(2*w x) • d w := by
    funext i
    change normCutSpatialPartial (fun y=>v y^2-w y^2) x i=_
    rw [actual_native_scalar_axis_sub i fv fw,
      actual_native_scalar_axis_square i vD,actual_native_scalar_axis_square i wD]
    rfl
  have b' : d B=Q x • d t+t x • d Q := by
    funext i
    change normCutSpatialPartial (fun y=>t y*Q y) x i=_
    rw [actual_native_spin_scalar_axis_mul t Q x i tD qD]
    simp only [d,actualNativeScalarAxisDifferential,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have c0 : d (fun _ => (2:ℝ))=0 := by
    funext i
    change fderiv ℝ (fun _ : SpaceModel=>(2:ℝ)) x (endUnitAxis i)=0
    rw [(hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).fderiv]
    rfl
  have cZ : d (fun y=> -Q y)= -(d Q) := by
    funext i
    change fderiv ℝ (fun y=> -Q y) x (endUnitAxis i)=_
    rw [fderiv_fun_neg]
    rfl
  have divE : actualHorizontalIntrinsicDivergence h e' x=
      2*actualHorizontalIntrinsicDivergence h e x := by
    rw [actual_native_intrinsic_divergence_smul h (fun _=>2) e x (differentiableAt_const _) eD]
    change dot (d (fun _=>2)) (e x)+_ = _
    rw [c0]
    simp [dot]
  have divZ : actualHorizontalIntrinsicDivergence h Z' x=
      dot (-(d Q)) (Z x)+(-Q x)*actualHorizontalIntrinsicDivergence h Z x := by
    rw [actual_native_intrinsic_divergence_smul h (fun y=> -Q y) Z x qD.neg ZD]
    change dot (d (fun y=> -Q y)) (Z x)+_ = _
    rw [cZ]
  have ePair (k : Tangent) : dot k (e' x)=2*dot (Eₕ k) (EStar S E b) := by
    have I : dot k (e' x)=2*dot k (e x) := by
      simp only [e',dot,Pi.smul_apply,smul_eq_mul]
      ring
    rw [I,eeq,actual_native_coordinate_dot_reads_orthonormal_pair]
  have zPair : dot (-(d Q)) (Z x)=dot (-(Eₕ (d Q))) (cross3 X S.c) := by
    rw [Zeq,actual_native_coordinate_dot_reads_orthonormal_pair]
    change dot (L.mulVec (-(d Q))) _=dot (-(L.mulVec (d Q))) _
    rw [Matrix.mulVec_neg]
  have fcq : Eₕ (d Q)=(2*v x) • Eₕ (d v)+(2*w x) • Eₕ (d w) := by
    change L.mulVec (d Q)=_
    rw [q',Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    rfl
  have fca : Eₕ (d A)=(2*v x) • Eₕ (d v)-(2*w x) • Eₕ (d w) := by
    change L.mulVec (d A)=_
    rw [a',Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul]
    rfl
  have fcb : Eₕ (d B)=Q x • Eₕ (d t)+t x • Eₕ (d Q) := by
    change L.mulVec (d B)=_
    rw [b',Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    rfl
  have select (b0 : B x≤A x) : actualNativeSwitchScalar A B x=d A := by
    funext i
    simp [actualNativeSwitchScalar,actualNativeScalarAxisDifferential,d,b0]
  have select' (b0 : ¬ B x≤A x) : actualNativeSwitchScalar A B x=d B := by
    funext i
    simp [actualNativeSwitchScalar,actualNativeScalarAxisDifferential,d,b0]
  change dot (actualNativeSwitchScalar A B x) (e' x)+
    max (A x) (B x)*actualHorizontalIntrinsicDivergence h e' x+actualHorizontalIntrinsicDivergence h Z' x=
      switchedDivergence S E X (Eₕ (d t)) (Eₕ (d v)) (Eₕ (d w)) b (v x) (w x) _ _
  rw [divE,divZ,zPair,fcq]
  have chk : (B x≤A x) ↔ S.t*(v x^2+w x^2)≤v x^2-w x^2 := by
    change t x*(v x^2+w x^2)≤v x^2-w x^2 ↔ _
    rw [teq]
  by_cases bx : B x≤A x
  · have gate := chk.mp bx
    rw [select bx,max_eq_left bx,ePair,fca]
    simp only [switchedDivergence,gate,ite_true,A,Q,
      actualPairedSwitchW,actualPairedSwitchA,dot,dot3,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      Pi.neg_apply,smul_eq_mul]
    ring
  · have gate : ¬ S.t*(v x^2+w x^2)≤v x^2-w x^2 := fun k=>bx (chk.mpr k)
    rw [select' bx,max_eq_right (le_of_lt (lt_of_not_ge bx)),ePair,fcb,fcq]
    simp only [switchedDivergence,gate,ite_false,B,Q,teq,
      actualPairedSwitchW,actualPairedSwitchB,dot,dot3,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      Pi.neg_apply,smul_eq_mul]
    ring

#print axioms actual_native_coordinate_dot_reads_orthonormal_pair
#print axioms actual_native_arbitrary_paired_switch_density_is_book
end
end EMClassification.Tod3.SwitchedFlux