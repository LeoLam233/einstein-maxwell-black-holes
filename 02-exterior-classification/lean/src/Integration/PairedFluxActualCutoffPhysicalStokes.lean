import integration_tod3.PairedFluxActualPhysicalWeakStokes
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent

/-! Localizing the actual C30R switched current in a true physical
collar. The product correction includes the weak tie set and
cancels pointwise over a genuine finite partition of unity.
No differentiation of the maximum as a smooth function is used. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_switch_cutoff_product
    (h : SpatialCov2) (A B χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent) (x : SpaceModel)
    (cd : DifferentiableAt ℝ χ x)
    (ed : ∀ i,DifferentiableAt ℝ (fun y=>E y i) x)
    (jd : ∀ i,DifferentiableAt ℝ (fun y=>J y i) x) :
    actualNativeSwitchIntrinsicDensity h A B (fun y=>χ y • E y) (fun y=>χ y • J y) x=
      χ x*actualNativeSwitchIntrinsicDensity h A B E J x+
      dot (fun i=>normCutSpatialPartial χ x i) (actualNativeSwitchVector A B E J x) := by
  let m := max (A x) (B x)
  let d := fun i=>normCutSpatialPartial χ x i
  unfold actualNativeSwitchIntrinsicDensity
  rw [actual_native_true_divergence_smul h χ E x cd ed,
    actual_native_true_divergence_smul h χ J x cd jd]
  have C : dot (actualNativeSwitchScalar A B x) (χ x • E x)=
      χ x*dot (actualNativeSwitchScalar A B x) (E x) := by
    unfold dot
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have D : dot d (actualNativeSwitchVector A B E J x)=
      m*(∑ i : Ix3,d i*E x i)+(∑ i : Ix3,d i*J x i) := by
    rw [actual_native_spin_dot_as_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change d i*(m*E x i+J x i)=m*(d i*E x i)+d i*J x i
    ring
  rw [C,D]
  ring

theorem actual_native_switch_partition_cancellation
    {I : Type*} (T : Finset I) (h : SpatialCov2)
    (A B : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (χ : I→SpaceModel→ℝ) (x : SpaceModel)
    (cd : ∀ k∈T,DifferentiableAt ℝ (χ k) x)
    (ed : ∀ i,DifferentiableAt ℝ (fun y=>E y i) x)
    (jd : ∀ i,DifferentiableAt ℝ (fun y=>J y i) x)
    (part : (fun y=>∑ k∈T,χ k y)=ᶠ[𝓝 x] (fun _=>(1:ℝ))) :
    (∑ k∈T,actualNativeSwitchIntrinsicDensity h A B
      (fun y=>χ k y • E y) (fun y=>χ k y • J y) x)=
      actualNativeSwitchIntrinsicDensity h A B E J x := by
  let V := actualNativeSwitchVector A B E J x
  let S := actualNativeSwitchIntrinsicDensity h A B E J x
  have diff (i : Ix3) : (∑ k∈T,normCutSpatialPartial (χ k) x i)=0 := by
    have H : fderiv ℝ (fun y=>∑ k∈T,χ k y) x=fderiv ℝ (fun _ : SpaceModel=>(1:ℝ)) x :=
      part.fderiv_eq
    rw [fderiv_fun_sum cd,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv] at H
    have Q := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) H
    simpa only [sum_apply,zero_apply,normCutSpatialPartial] using Q
  have P (k : I) (hk : k∈T) : actualNativeSwitchIntrinsicDensity h A B
      (fun y=>χ k y • E y) (fun y=>χ k y • J y) x=
      χ k x*S+∑ i : Ix3,normCutSpatialPartial (χ k) x i*V i := by
    rw [actual_native_switch_cutoff_product h A B (χ k) E J x (cd k hk) ed jd,
      actual_native_spin_dot_as_sum]
  have Q : (∑ k∈T,∑ i : Ix3,normCutSpatialPartial (χ k) x i*V i)=0 := by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,diff,zero_mul,Finset.sum_const_zero]
  change (∑ k∈T,actualNativeSwitchIntrinsicDensity h A B
      (fun y=>χ k y • E y) (fun y=>χ k y • J y) x)=S
  have X : (∑ k∈T,χ k x)=1 := part.self_of_nhds
  rw [Finset.sum_congr rfl P,Finset.sum_add_distrib,Q,add_zero,←Finset.sum_mul,X,one_mul]

theorem actual_native_cutoff_switch_Stokes
    (h : SpatialCov2) (H : ∀ i j,ContDiff ℝ ∞ (fun y=>h y i j))
    (sy : ∀ y i j,h y i j=h y j i)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (A B χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hE : ∀ i,ContDiff ℝ ∞ (fun y=>E y i)) (hJ : ∀ i,ContDiff ℝ ∞ (fun y=>J y i))
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (edge₁ : ∀ y t,χ (actualSpaceCubeCL.symm ((u,y),t))=0 ∧ χ (actualSpaceCubeCL.symm ((l,y),t))=0)
    (edge₂ : ∀ x t,χ (actualSpaceCubeCL.symm ((x,v),t))=0 ∧ χ (actualSpaceCubeCL.symm ((x,k),t))=0) :
    let R := actualNativeSpinCollarBox l u k v a b
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let V := actualNativeSwitchVector A B E J
    (∫ x in actualSpaceCubeEquiv ⁻¹' R,
      actualHorizontalChartDensity h x*(χ x*actualNativeSwitchIntrinsicDensity h A B E J x+
        dot (fun i=>normCutSpatialPartial χ x i) (V x)))=
      (∫ q,χ (actualSpaceCubeCL.symm (q,b))*actualNativeSpinCollarFace h V b q ∂μ)-
        (∫ q,χ (actualSpaceCubeCL.symm (q,a))*actualNativeSpinCollarFace h V a q ∂μ) := by
  let Ec := fun x=>χ x • E x
  let Jc := fun x=>χ x • J x
  let V := actualNativeSwitchVector A B E J
  let W := actualNativeSwitchVector A B Ec Jc
  have b₁ (y t : ℝ) := edge₁ y t
  have b₂ (x t : ℝ) := edge₂ x t
  have T := actual_native_switch_stokes_physical_collar h H sy po A B Ec Jc hA hB
    (fun i=>hχ.mul (hE i)) (fun i=>hχ.mul (hJ i)) l u k v a b lu kv ab
    (fun y t=>by simp [actualCubeSwitchFlux,actualNativeSwitchWeightedVector,Ec,Jc,(b₁ y t).1,(b₁ y t).2])
    (fun x t=>by simp [actualCubeSwitchFlux,actualNativeSwitchWeightedVector,Ec,Jc,(b₂ x t).1,(b₂ x t).2])
  dsimp only at T ⊢
  have P (x : SpaceModel) : actualNativeSwitchIntrinsicDensity h A B Ec Jc x=
      χ x*actualNativeSwitchIntrinsicDensity h A B E J x+
        dot (fun i=>normCutSpatialPartial χ x i) (V x) :=
    actual_native_switch_cutoff_product h A B χ E J x (hχ.differentiable (by simp) x)
      (fun i=>(hE i).differentiable (by simp) x) (fun i=>(hJ i).differentiable (by simp) x)
  have Q (s : ℝ) (q : ℝ×ℝ) : actualNativeSpinCollarFace h W s q=
      χ (actualSpaceCubeCL.symm (q,s))*actualNativeSpinCollarFace h V s q := by
    let x := actualSpaceCubeCL.symm (q,s)
    unfold actualNativeSpinCollarFace
    change nativeSpinFaceMetricArea (h x)*nativeSpinMetricPair (h x) (W x) (nativeSpinFaceNormal (h x))=
      χ x*(nativeSpinFaceMetricArea (h x)*nativeSpinMetricPair (h x) (V x) (nativeSpinFaceNormal (h x)))
    rw [actual_native_spin_face_flux _ (sy x) (po x) (W x),
      actual_native_spin_face_flux _ (sy x) (po x) (V x)]
    change actualHorizontalChartDensity h x*(max (A x) (B x)*(χ x*E x 2)+χ x*J x 2)=
      χ x*(actualHorizontalChartDensity h x*(max (A x) (B x)*E x 2+J x 2))
    ring
  simp only [P,show actualNativeSwitchVector A B Ec Jc=W from rfl,Q] at T
  exact T

#print axioms actual_native_switch_cutoff_product
#print axioms actual_native_switch_partition_cancellation
#print axioms actual_native_cutoff_switch_Stokes
end
end EMClassification.Tod3.SwitchedFlux
