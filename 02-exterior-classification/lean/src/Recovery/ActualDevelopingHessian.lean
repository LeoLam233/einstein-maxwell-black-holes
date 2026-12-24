import integration_tod3.RecoveryActualDevelopingDifferential

/-! C30R L5287: in a genuine written Cartesian chart, the second
derivative of the actual developed point equals Γ times its first
derivative. Its exact coefficient bound uses only first metric jets,
the inverse metric, and the original developed Gram identity. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_developing_same_written_Hessian
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (z : SpaceModel→Spin)
    (Y : SpaceModel→SpaceModel)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ m,ContDiffOn ℝ ∞ (fun y=>z y m) Ω)
    (par : ∀ y∈Ω,∀ i,actualNativeSpinCov h i z y=0)
    (dev : ∀ y∈Ω,HasFDerivAt Y
      (actualNativeCoframeVector (actualNativeParallelSpinCoframe h z y)) y)
    (x : SpaceModel) (hx : x∈Ω) (a i j : Ix3) :
    normCutSpatialPartial (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x i=
      ∑ k : Ix3,(fderiv ℝ Y x (endUnitAxis k) a)*
        normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k := by
  let W := actualNativeParallelSpinCoframe h z
  have read (y : SpaceModel) (hy : y∈Ω) (j : Ix3) :
      fderiv ℝ Y y (endUnitAxis j) a=W y a j := by
    rw [(dev y hy).fderiv,actual_native_coframe_vector_component,actual_native_spatial_row_axis]
  have Q : (fun y=>fderiv ℝ Y y (endUnitAxis j) a)=ᶠ[𝓝 x](fun y=>W y a j) :=
    (O.eventually_mem hx).mono (fun y hy=>read y hy j)
  have A : normCutSpatialPartial (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x i=
      normCutSpatialPartial (fun y=>W y a j) x i := by
    unfold normCutSpatialPartial
    rw [Q.fderiv_eq]
  have E := actual_native_parallel_spin_coframe_covariant_constant Ω O h x hx H S P z
    (fun m=>((Z m).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)) i (par x hx i)
  have B := congrArg (fun M : SpinRealMatrix=>M a j) E
  change normCutSpatialPartial (fun y=>W y a j) x i=(W x*actualNativeSpinGamma h i x) a j at B
  rw [A,B,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _=>by rw [read x hx k]; rfl)

theorem actual_native_developing_component_price (B g : SpinRealMatrix)
    (gram : B.transpose*B=g) (L : ℝ) (hL : 0≤L) (a j : Ix3) (gL : g j j≤L^2) :
    |B a j|≤L := by
  have N : (∑ k : Ix3,(B k j)^2)=g j j := by
    rw [←gram,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (B i j)^2=B i j*B i j
    ring
  have Q : (B a j)^2≤∑ k : Ix3,(B k j)^2 :=
    Finset.single_le_sum (fun k _=>sq_nonneg (B k j)) (Finset.mem_univ a)
  have K : (B a j)^2≤L^2 := (Q.trans_eq N).trans gL
  by_contra! bad
  have pp := mul_pos (sub_pos.mpr bad) (show 0 < |B a j| + L by
    exact add_pos_of_pos_of_nonneg (hL.trans_lt bad) hL)
  rw [←sq_abs] at K
  nlinarith only [K,pp]

theorem actual_developing_same_written_Hessian_price
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (z : SpaceModel→Spin)
    (Y : SpaceModel→SpaceModel)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ m,ContDiffOn ℝ ∞ (fun y=>z y m) Ω)
    (par : ∀ y∈Ω,∀ i,actualNativeSpinCov h i z y=0)
    (dev : ∀ y∈Ω,HasFDerivAt Y
      (actualNativeCoframeVector (actualNativeParallelSpinCoframe h z y)) y)
    (x : SpaceModel) (hx : x∈Ω) (U : sqSpin (z x)=1)
    (L K A : ℝ) (L0 : 0≤L) (K0 : 0≤K) (A0 : 0≤A)
    (diag : ∀ j,h x j j≤L^2) (inv : ∀ i j,|((h x)⁻¹) i j|≤K)
    (der : ∀ i j k,|normCutSpatialPartial (fun y=>h y i j) x k|≤A)
    (a i j : Ix3) :
    |normCutSpatialPartial (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x i|≤
      (27/2)*L*K*A := by
  let W := actualNativeParallelSpinCoframe h z x
  have G : W.transpose*W=h x :=
    (actual_native_parallel_spin_coframe_metric_and_orientation h z x (S x hx) (P x hx) U).1
  have b (k : Ix3) : |fderiv ℝ Y x (endUnitAxis k) a|≤L := by
    rw [(dev x hx).fderiv,actual_native_coframe_vector_component,actual_native_spatial_row_axis]
    exact actual_native_developing_component_price W (h x) G L L0 a k (diag k)
  rw [actual_developing_same_written_Hessian Ω O h z Y H S P Z par dev x hx a i j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Ix3,L*((9/2)*K*A) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,norm_original_true_spatial_Christoffel_axes]
      have W := norm_original_true_spatial_Christoffel_price h x K A K0 A0 inv der k i j
      rw [norm_original_true_spatial_Christoffel_axes] at W
      exact mul_le_mul (b k) W (abs_nonneg _) L0
    _=_ := by simp only [Fin.sum_univ_three]; ring

#print axioms actual_developing_same_written_Hessian
#print axioms actual_native_developing_component_price
#print axioms actual_developing_same_written_Hessian_price
end
end EMClassification.Tod3.SpinClifford
