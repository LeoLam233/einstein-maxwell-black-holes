import integration_tod3.RestActualSpatialTwoformCofactor
import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98

/-! The actual E★ and Z can be priced in a genuine rescaled end
coordinate system that is not among the measuring charts of the Gauss
atlas. Both are evaluated on the very same differential of the height.
The E★ orientation is transported by the one actual Jacobian; Z
uses two raises by the very same measured metric. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford RestHarmonic Recovery
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8200000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

private theorem same_scalar_differential_pairing_in_a_genuine_local_chart
    (φ : M→ℝ) (e : OpenPartialHomeomorph M SpaceModel) (x : M) (xe : x∈e.source)
    (d : DifferentiableAt ℝ (φ ∘ (A.chart x).symm) (A.chart x x))
    (s : DifferentiableAt ℝ (A.chart x ∘ e.symm) (e x))
    (W : RestActualSpatialDivergenceField A) (v : SpaceModel)
    (push : fderiv ℝ (A.chart x ∘ e.symm) (e x) v=W.vector x (A.chart x x)) :
    W.pairing φ x=∑i : Ix3,normCutSpatialPartial (φ ∘ e.symm) (e x) i*v i := by
  let q := A.chart x
  let z := e x
  let F := q ∘ e.symm
  have sq : F z=q x := congrArg (q : M→SpaceModel) (e.left_inv xe)
  have near : ∀ᶠ y in 𝓝 z,e.symm y∈q.source := by
    have hc := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xe))).tendsto
    rw [e.left_inv xe] at hc
    exact hc.eventually (q.open_source.mem_nhds (A.memSource x))
  have germ : φ ∘ e.symm=ᶠ[𝓝 z](φ ∘ q.symm) ∘ F := near.mono (fun y hy=>by
    change φ (e.symm y)=φ (q.symm (q (e.symm y)))
    rw [q.left_inv hy])
  have hD : DifferentiableAt ℝ (φ ∘ q.symm) (F z) := by rw [sq];exact d
  have row := (hD.hasFDerivAt.comp z s.hasFDerivAt).fderiv
  rw [←germ.fderiv_eq] at row
  have atV := congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L v) row
  change (fderiv ℝ (φ ∘ e.symm) z) v =
    (fderiv ℝ (φ ∘ q.symm) (F z)) ((fderiv ℝ F z) v) at atV
  have Dv : fderiv ℝ F z v=W.vector x (A.chart x x) := push
  rw [sq,Dv] at atV
  change (fderiv ℝ (φ ∘ e.symm) z) v = W.pairing φ x at atV
  calc
    _ = (fderiv ℝ (φ ∘ e.symm) z) v := atV.symm
    _ = (fderiv ℝ (φ ∘ e.symm) z) (∑i : Ix3,v i • endUnitAxis i) :=
      congrArg (fderiv ℝ (φ ∘ e.symm) z) (sum_smul_endUnitAxis v).symm
    _ = _ := by
      rw [map_sum]
      unfold normCutSpatialPartial
      simp only [map_smul,smul_eq_mul,mul_comm] <;> rfl

theorem the_same_physical_Maxwell_density_and_twice_raised_curvature_pair_with_the_original_depth_in_any_genuine_scaled_coordinates
    (e : OpenPartialHomeomorph M SpaceModel) (x : M) (xe : x∈e.source)
    (φ : M→ℝ) (d : DifferentiableAt ℝ (φ ∘ (A.chart x).symm) (A.chart x x))
    (s : DifferentiableAt ℝ (A.chart x ∘ e.symm) (e x))
    (E Z : RestActualSpatialDivergenceField A)
    (B Ω B' Ω' h' : SpinRealMatrix) (b b' : Tangent) (ε₀ : ℝ)
    (εb : |ε₀|≤1) (Bskew : ∀i j,B i j= -B j i) (hpos : 0<h'.det) :
    let h := A.metric x (A.chart x x)
    let J := actualSpatialTransferMatrix (fderiv ℝ (A.chart x ∘ e.symm) (e x))
    h'=J.transpose*h*J → B'=J.transpose*B*J → Ω'=J.transpose*Ω*J → b'=J.transpose.mulVec b →
    (∀i,E.vector x (A.chart x x) i=ε₀*restActualSpatialCyclicDensity B i/Real.sqrt h.det) →
    (∀i,Z.vector x (A.chart x x) i=(h⁻¹.mulVec (Ω.mulVec (h⁻¹.mulVec b))) i) →
    ∃ ε : ℝ, |ε|≤1 ∧ ε*J.det=ε₀*|J.det| ∧
      let dz := normCutSpatialPartial (φ ∘ e.symm) (e x)
      E.pairing φ x=∑i : Ix3,dz i*(ε*restActualSpatialCyclicDensity B' i/Real.sqrt h'.det) ∧
      Z.pairing φ x=∑i : Ix3,dz i*(h'⁻¹.mulVec (Ω'.mulVec (h'⁻¹.mulVec b'))) i := by
  intro h J hEq bEq oEq sEq Eread Zread
  have dh : 0<h.det := A.metricPositive x _ ((A.chart x).map_source (A.memSource x))
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr dh.ne'
  have ju : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro no
    have det := congrArg Matrix.det hEq
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at det
    exact hpos.ne' det
  let ε := ε₀*(|J.det|/J.det)
  have εsig : ε*J.det=ε₀*|J.det| := by
    unfold ε
    field_simp [ju.ne_zero] <;> ring
  have εabs : |ε|≤1 := by
    have Jabs : |J.det|≠0 := abs_ne_zero.mpr ju.ne_zero
    unfold ε
    rw [abs_mul,abs_div,abs_abs,div_self Jabs,mul_one]
    exact εb
  let u : Tangent := fun i=>ε*restActualSpatialCyclicDensity B' i/Real.sqrt h'.det
  let v : Tangent := h'⁻¹.mulVec (Ω'.mulVec (h'⁻¹.mulVec b'))
  have Ecov : J.mulVec u=(fun i=>E.vector x (A.chart x x) i) := by
    have hE := rest_actual_oriented_spatial_cyclic_true_vector_coordinates h B J ε ε₀ dh ju εsig Bskew
    change J.mulVec (fun i=>ε*restActualSpatialCyclicDensity (J.transpose*B*J) i/
      Real.sqrt (J.transpose*h*J).det) = _ at hE
    unfold u
    rw [hEq,bEq,hE]
    exact funext (fun i=>(Eread i).symm)
  have shift : J.mulVec (h'⁻¹.mulVec b')=h⁻¹.mulVec b := by
    rw [sEq]
    exact rest_mass_spatial_raising_same_Gram_recharts h h' J hu ju hEq b
  have inner : Ω'.mulVec (h'⁻¹.mulVec b')=J.transpose.mulVec (Ω.mulVec (h⁻¹.mulVec b)) := by
    rw [oEq,←shift]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc] <;> rfl
  have Zcov : J.mulVec v=(fun i=>Z.vector x (A.chart x x) i) := by
    unfold v
    rw [inner,rest_mass_spatial_raising_same_Gram_recharts h h' J hu ju hEq]
    exact funext (fun i=>(Zread i).symm)
  let D := fderiv ℝ (A.chart x ∘ e.symm) (e x)
  let eu : SpaceModel := WithLp.toLp 2 u
  let zv : SpaceModel := WithLp.toLp 2 v
  have Epush : D eu=E.vector x (A.chart x x) := by
    apply PiLp.ext
    intro i
    exact (congrFun (actual_spatial_transfer_vector D eu) i).symm.trans (congrFun Ecov i)
  have Zpush : D zv=Z.vector x (A.chart x x) := by
    apply PiLp.ext
    intro i
    exact (congrFun (actual_spatial_transfer_vector D zv) i).symm.trans (congrFun Zcov i)
  exact ⟨ε,εabs,εsig,same_scalar_differential_pairing_in_a_genuine_local_chart φ e x xe d s E eu Epush,
    same_scalar_differential_pairing_in_a_genuine_local_chart φ e x xe d s Z zv Zpush⟩

#print axioms the_same_physical_Maxwell_density_and_twice_raised_curvature_pair_with_the_original_depth_in_any_genuine_scaled_coordinates
end
end EMClassification.Tod3.C30RSeatFlux
