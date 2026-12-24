import integration_tod3.SpinActualSpatialCoordinateConnectionBase
import integration_tod3.SpinActualFullSignedOverlapLift

/-! Actual nonlinear overlap covariance of the physical 3D
Christoffel connection; this does not assume a coordinate-free
Levi-Civita object as a separate datum. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

def actualSpatialConnectionGauge (J R C U : SpinRealMatrix) : SpinRealMatrix := R*C*J+R*U

theorem actual_native_spatial_gauge_metric (J R G C U : SpinRealMatrix) (h : J*R=1) :
    U.transpose*G*J+J.transpose*(C.transpose*G+G*C)*J+J.transpose*G*U=
      (actualSpatialConnectionGauge J R C U).transpose*(J.transpose*G*J)+
        (J.transpose*G*J)*(actualSpatialConnectionGauge J R C U) := by
  have read : J*actualSpatialConnectionGauge J R C U=C*J+U := by
    unfold actualSpatialConnectionGauge
    rw [mul_add]
    have e₁ : J*(R*C*J)=(J*R)*C*J := by noncomm_ring
    have e₂ : J*(R*U)=(J*R)*U := by noncomm_ring
    rw [e₁,e₂,h,one_mul,one_mul]
  have a : (actualSpatialConnectionGauge J R C U).transpose*(J.transpose*G*J)=
      (J*actualSpatialConnectionGauge J R C U).transpose*G*J := by
    rw [Matrix.transpose_mul]
    noncomm_ring
  have b : (J.transpose*G*J)*(actualSpatialConnectionGauge J R C U)=
      J.transpose*G*(J*actualSpatialConnectionGauge J R C U) := by noncomm_ring
  rw [a,b,read,Matrix.transpose_add,Matrix.transpose_mul]
  noncomm_ring

theorem actual_native_spatial_matrix_gauge_torsion (J R : SpinRealMatrix) (C U : Ix3→SpinRealMatrix)
    (hC : actualSpatialConnectionTorsionFree C) (hU : ∀ i j a,U i a j=U j a i) :
    actualSpatialConnectionTorsionFree (fun i=>actualSpatialConnectionGauge J R (∑ a,J a i • C a) (U i)) := by
  intro i j k
  change actualSpatialConnectionGauge J R (∑ a,J a i • C a) (U i) k j=
    actualSpatialConnectionGauge J R (∑ a,J a j • C a) (U j) k i
  unfold actualSpatialConnectionGauge
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have e :
      (∑ c,(∑ b,R k b*(∑ n,J n i*C n b c))*J c j)=
        ∑ c,(∑ b,R k b*(∑ n,J n j*C n b c))*J c i := by
    calc
      _=∑ b,R k b*(∑ c,∑ n,J n i*C n b c*J c j) := by
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
      _=∑ b,R k b*(∑ c,∑ n,J n j*C n b c*J c i) := by
        apply Finset.sum_congr rfl
        intro b _
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro n _
        rw [hC c n b]
        ring
      _=_ := by
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
  rw [e]
  simp only [hU i j]

theorem actual_native_spatial_matrix_product_diff (P Q : SpaceModel→SpinRealMatrix) (x : SpaceModel)
    (pd : ∀ a b,DifferentiableAt ℝ (fun y=>P y a b) x)
    (qd : ∀ a b,DifferentiableAt ℝ (fun y=>Q y a b) x) (a b : Ix3) :
    DifferentiableAt ℝ (fun y=>(P y*Q y) a b) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum (fun c (_ : c∈Finset.univ)=>(pd a c).mul (qd c b))

def actualNativeSpatialOldConnection (f : SpaceModel→SpaceModel) (h : SpatialCov2)
    (x : SpaceModel) (i : Ix3) : SpinRealMatrix :=
  ∑ a,actualNativeSpatialJacobian f x a i • actualNativeSpinGamma h a (f x)

theorem actual_native_spatial_Christoffel_chart_gauge
    (h : SpatialCov2) (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x) (hJ : IsUnit (actualNativeSpatialJacobian f x).det)
    (hd : IsUnit (h (f x)).det) (hs : ∀ᶠ y in 𝓝 (f x),(h y).transpose=h y)
    (hdiff : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) (f x)) (i : Ix3) :
    actualNativeSpinGamma (actualNativeSpatialMetricPull h f) i x=
      actualSpatialConnectionGauge (actualNativeSpatialJacobian f x) (actualNativeSpatialJacobian f x)⁻¹
        (actualNativeSpatialOldConnection f h x i) (actualNativeSpinPartialMatrix (actualNativeSpatialJacobian f) i x) := by
  let J := actualNativeSpatialJacobian f
  let R := (J x)⁻¹
  let G := h ∘ f
  let γ := actualNativeSpatialMetricPull h f
  let C := actualNativeSpatialOldConnection f h x
  let U := fun d=>actualNativeSpinPartialMatrix J d x
  let B := fun d=>actualSpatialConnectionGauge (J x) R (C d) (U d)
  obtain ⟨Jd,Hess⟩ := actual_native_spatial_jacobian_has_real_Hessian f x hf
  have fd := hf.differentiableAt (by decide)
  have Gd (a b : Ix3) : DifferentiableAt ℝ (fun y=>G y a b) x := (hdiff a b).comp x fd
  have Jr : J x*R=1 := Matrix.mul_nonsing_inv _ hJ
  have inv : IsUnit (γ x).det := by
    change IsUnit ((J x).transpose*G x*J x).det
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hJ.mul hd).mul hJ
  have sym : ∀ᶠ y in 𝓝 x,(γ y).transpose=γ y := by
    have near := fd.continuousAt.tendsto.eventually hs
    filter_upwards [near] with y hy
    change ((J y).transpose*h (f y)*J y).transpose=(J y).transpose*h (f y)*J y
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hy,Matrix.mul_assoc]
  have compRule (d : Ix3) :
      actualNativeSpinPartialMatrix G d x=(C d).transpose*G x+G x*C d := by
    rw [actual_native_spatial_matrix_partial_comp f h x d fd hdiff]
    change (∑ a,J x a d • actualNativeSpinMetricPartial h a (f x))=_
    simp only [actual_native_spin_metric_compatible h _ (f x) hd hs]
    unfold C actualNativeSpatialOldConnection G J
    simp only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_add,Finset.sum_add_distrib,Function.comp_apply]
  have cb (d : Ix3) : actualNativeSpinMetricPartial γ d x=
      (B d).transpose*γ x+γ x*B d := by
    have H : actualNativeSpinPartialMatrix γ d x=
        (U d).transpose*G x*J x+(J x).transpose*((C d).transpose*G x+G x*C d)*J x+
          (J x).transpose*G x*U d := by
      change actualNativeSpinPartialMatrix (fun y=>(J y).transpose*G y*J y) d x=_
      rw [actual_native_spin_PartialMatrix_mul (fun y=>(J y).transpose*G y) J d x
        (actual_native_spatial_matrix_product_diff _ _ x (fun a b=>Jd b a) Gd) Jd,
        actual_native_spin_PartialMatrix_mul (fun y=>(J y).transpose) G d x (fun a b=>Jd b a) Gd,
        actual_native_spin_PartialMatrix_transpose J d x,compRule d]
      unfold U
      noncomm_ring
    exact H.trans (actual_native_spatial_gauge_metric (J x) R (G x) (C d) (U d) Jr)
  have t : actualSpatialConnectionTorsionFree B := actual_native_spatial_matrix_gauge_torsion
    (J x) R (fun a=>actualNativeSpinGamma h a (f x)) U (actual_native_spatial_Gamma_torsion h (f x) hs) (fun i j a=>Hess a i j)
  exact (actual_native_spatial_metric_connection_unique γ x B inv sym t cb i).symm

theorem actual_native_spatial_Christoffel_germ {h g : SpatialCov2} {x : SpaceModel}
    (same : h=ᶠ[𝓝 x] g) (i : Ix3) :
    actualNativeSpinGamma h i x=actualNativeSpinGamma g i x := by
  have d (a b j : Ix3) : normCutSpatialPartial (fun y=>h y a b) x j=
      normCutSpatialPartial (fun y=>g y a b) x j := by
    have E : (fun y=>h y a b)=ᶠ[𝓝 x](fun y=>g y a b) :=
      same.mono (fun y hy=>congrArg (fun Q : SpinRealMatrix=>Q a b) hy)
    exact congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis j)) E.fderiv_eq
  ext k j
  change normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k=
      normCutIntrinsicGamma g x (endUnitAxis i) (endUnitAxis j) k
  simp only [norm_original_true_spatial_Christoffel_axes,d,same.self_of_nhds]

variable {M : Type*} [TopologicalSpace M]

theorem ActualSpatialMetricAtlas.actual_same_atlas_spatial_Christoffel
    (A : ActualSpatialMetricAtlas M) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (smooth : ∀ d e,ContDiffOn ℝ ∞ (A.transition d e) (A.spinOverlap d e))
    (symmetric : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y) (i : Ix3) :
    let f := A.transition p q
    let z := A.chart p x
    let J := actualNativeSpatialJacobian f z
    actualNativeSpinGamma (A.metric p) i z=
      actualSpatialConnectionGauge J J⁻¹ (actualNativeSpatialOldConnection f (A.metric q) z i)
        (actualNativeSpinPartialMatrix (actualNativeSpatialJacobian f) i z) := by
  let z := A.chart p x
  let f := A.transition p q
  let J := actualNativeSpatialJacobian f z
  have P : z∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨(A.chart p).map_source hp,?_⟩
    change (A.chart p).symm ((A.chart p) x)∈(A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have Q : f z∈(A.chart q).target := by
    rw [show f z=A.chart q x from A.transition_reads hp]
    exact (A.chart q).map_source hq
  have near : ∀ᶠ y in 𝓝 z,y∈(A.spinOverlap p q : Set SpaceModel) := (A.spinOverlap p q).isOpen.mem_nhds P
  have same : A.metric p=ᶠ[𝓝 z] actualNativeSpatialMetricPull (A.metric q) f := near.mono (fun w hw=>by
    have C := A.metricTransition p q ((A.chart p).symm w) ⟨(A.chart p).map_target hw.1,hw.2⟩
    rwa [(A.chart p).right_inv hw.1] at C)
  have j : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro Z
    have E := congrArg Matrix.det same.self_of_nhds
    change (A.metric p z).det=(J.transpose*A.metric q (f z)*J).det at E
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Z,zero_mul,mul_zero] at E
    exact (A.metricPositive p z P.1).ne' E
  have g := ((smooth p q z P).contDiffAt near).of_le (by simp : (2:WithTop ENat)≤∞)
  have hqN : ∀ᶠ y in 𝓝 (f z),y∈(A.chart q).target := (A.chart q).open_target.mem_nhds Q
  change actualNativeSpinGamma (A.metric p) i z=_
  rw [actual_native_spatial_Christoffel_germ same]
  exact actual_native_spatial_Christoffel_chart_gauge (A.metric q) f z g j
    (isUnit_iff_ne_zero.mpr (A.metricPositive q _ Q).ne') (hqN.mono (symmetric q))
    (fun a b=>((A.metricSmooth q a b _ Q).contDiffAt hqN).differentiableAt (by simp)) i

#print axioms actual_native_spatial_Christoffel_chart_gauge
#print axioms actual_native_spatial_Christoffel_germ
#print axioms ActualSpatialMetricAtlas.actual_same_atlas_spatial_Christoffel
end
end EMClassification.Tod3.SpinClifford