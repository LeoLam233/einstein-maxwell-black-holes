import integration_tod3.RestActualSpatialSectionCoordinates
import integration_tod3.RestActualOriginalKomarNative

/-! On the actual marked section, restrict the very same physical
two-form and preserve both exterior differentiation and the exact
chart transition law. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem rest_mass_actual_two_pull_any_ambient_tangents
    (f : SpaceTimeModel→SpaceTimeModel) (B : Cov2) (z u v : SpaceTimeModel)
    (h : DifferentiableAt ℝ f z) :
    chartB (actualCoordinatePull f B) z u v=
      chartB B (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  have E (i j : Ix4) :
      chartB (actualCoordinatePull f B) z (eAxis i) (eAxis j)=
        chartB B (f z) (fderiv ℝ f z (eAxis i)) (fderiv ℝ f z (eAxis j)) :=
    (chartB_axes _ _ _ _).trans (actual_coordinatePull_chartB f B z h i j)
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,E]

theorem rest_mass_actual_spatial_form_expand_matrix
    (f : SpaceModel→SpaceTimeModel) (B : Cov2) (z : SpaceModel)
    (hf : DifferentiableAt ℝ f z) (J : Matrix Ix3 Ix3 ℝ) (i j : Ix3) :
    let u := ∑ a : Ix3,J a i • endUnitAxis a
    let v := ∑ a : Ix3,J a j • endUnitAxis a
    chartB B (f z) (fderiv ℝ f z u) (fderiv ℝ f z v)=
      (J.transpose*restMassActualSpatialPullTwo f B z*J) i j := by
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian f B z hf]
  ring

theorem RestActualSpatialSectionCoordinates.form_overlap
    {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) (B : MetricField M)
    (p q x : Y) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    restMassActualSpatialPullTwo (P.read p) (coordTensor B (P.anchor p)) (A.chart p x)=
      J.transpose*restMassActualSpatialPullTwo (P.read q) (coordTensor B (P.anchor q)) (A.chart q x)*J := by
  let y := A.chart p x
  let z := A.chart q x
  let e := extChartAt STModel (P.anchor p)
  let f := extChartAt STModel (P.anchor q)
  let F := e ∘ f.symm
  let J := actualSpatialJacobian (A.transition p q) y
  let L := fderiv ℝ (A.transition p q) y
  let vp := P.read p y
  let vq := P.read q z
  let Q := coordTensor B (P.anchor q)
  let Z := coordTensor B (P.anchor p)
  have Hq : DifferentiableAt ℝ (P.read q) z :=
    (((P.smooth q) z ((A.chart q).map_source hx.2)).contDiffAt
      ((A.chart q).open_target.mem_nhds ((A.chart q).map_source hx.2))).differentiableAt (by simp)
  have Hp : DifferentiableAt ℝ (P.read p) y :=
    (((P.smooth p) y ((A.chart p).map_source hx.1)).contDiffAt
      ((A.chart p).open_target.mem_nhds ((A.chart p).map_source hx.1))).differentiableAt (by simp)
  have VP : vp=e (ι x) := P.read_on_source hx.1
  have VQ : vq=f (ι x) := P.read_on_source hx.2
  have FV : F vq=vp := by
    rw [VQ,VP]
    exact congrArg e (f.left_inv (P.ambient q x hx.2))
  have fD : DifferentiableAt ℝ F vq := by
    rw [VQ]
    exact (actualTransition_contDiffAt_two (P.ambient q x hx.2) (P.ambient p x hx.1)).differentiableAt (by decide)
  have T : Q vq=actualCoordinatePull F Z vq := by
    rw [VQ]
    exact (actual_writtenTensor_pull_on_overlap B (P.ambient q x hx.2) (P.ambient p x hx.1)).eq_of_nhds
  have qB (u v : SpaceTimeModel) : chartB Q vq u v=
      chartB Z vp (fderiv ℝ F vq u) (fderiv ℝ F vq v) := by
    rw [←FV,←rest_mass_actual_two_pull_any_ambient_tangents F Z vq u v fD]
    simp only [chartB_eval,T]
  have D := P.true_overlap_chain p q x hx
  change fderiv ℝ (P.read p) y=((fderiv ℝ F vq).comp (fderiv ℝ (P.read q) z)).comp L at D
  have Js (i : Ix3) : L (endUnitAxis i)=∑ a : Ix3,J a i • endUnitAxis a := by
    change L (endUnitAxis i)=∑ a : Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  change restMassActualSpatialPullTwo (P.read p) Z y=J.transpose*restMassActualSpatialPullTwo (P.read q) Q z*J
  ext i j
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ Hp,D]
  simp only [ContinuousLinearMap.comp_apply]
  rw [←qB,Js i,Js j]
  exact rest_mass_actual_spatial_form_expand_matrix _ _ _ Hq J i j

def RestActualSpatialSectionCoordinates.closedOrientedForm
    {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) (Do : IsOpen D)
    (B : MetricField M)
    (hB : ∀ p i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B p z i j)
      ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' D))
    (hClosed : ∀ p z,z∈((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' D)→
      (coordTensor B p z).transpose= -coordTensor B p z ∧ exteriorDerivative (coordTensor B p) z=0)
    (σ : Y→SpaceModel→ℝ)
    (σlocal : ∀ p y,y∈(A.chart p).target→σ p=ᶠ[𝓝 y](fun _=>σ p y))
    (σchange : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
      σ p (A.chart p x)*J.det=σ q (A.chart q x)*|J.det|) :
    RestActualSpatialClosedOrientedTwo A := by
  refine {
    form := fun p=>restMassActualSpatialPullTwo (P.read p) (coordTensor B (P.anchor p))
    smoothForm:=P.form_smooth B hB
    skew:=?_
    sign:=σ
    signLocal:=σlocal
    signChange:=σchange
    physicalPull:=P.form_overlap B
    closed:=?_}
  · intro p y hy i j
    have d : DifferentiableAt ℝ (P.read p) y := (((P.smooth p) y hy).contDiffAt ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)
    have H := (hClosed (P.anchor p) (P.read p y) (P.read_mem hy)).1
    have K (a b : Ix4) : coordTensor B (P.anchor p) (P.read p y) a b=
        -coordTensor B (P.anchor p) (P.read p y) b a :=
      congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M b a) H
    rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian (P.read p) (coordTensor B (P.anchor p)) y d,
      rest_mass_actual_spatial_pull_two_reads_true_jacobian (P.read p) (coordTensor B (P.anchor p)) y d,chartB_eval,chartB_eval]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [K a b]
    ring
  · intro p y hy
    let e := extChartAt STModel (P.anchor p)
    have Uo : IsOpen (e.target ∩ e.symm ⁻¹' D) := (continuousOn_extChartAt_symm (I:=STModel) (P.anchor p)).isOpen_inter_preimage
      (isOpen_extChartAt_target (P.anchor p)) Do
    have Q := P.read_mem hy
    have hP : ContDiffAt ℝ 2 (P.read p) y :=
      (((P.smooth p) y hy).contDiffAt ((A.chart p).open_target.mem_nhds hy)).of_le (by simp)
    have hD : MetricJetAt (coordTensor B (P.anchor p)) (P.read p y) := fun i j=>
      (((hB (P.anchor p) i j) _ Q).contDiffAt (Uo.mem_nhds Q)).differentiableAt (by simp)
    exact rest_mass_actual_spatial_pull_commutes_closed_two_on_physical_section (P.read p)
      (coordTensor B (P.anchor p)) y hP hD (hClosed _ _ Q).1 (hClosed _ _ Q).2

#print axioms rest_mass_actual_two_pull_any_ambient_tangents
#print axioms rest_mass_actual_spatial_form_expand_matrix
#print axioms RestActualSpatialSectionCoordinates.form_overlap
#print axioms RestActualSpatialSectionCoordinates.closedOrientedForm
end
end EMClassification.Tod3.RestHarmonic
