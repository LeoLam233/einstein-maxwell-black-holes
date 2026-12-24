import integration_tod3.RestActualSpatialKomarImmersion
import integration_tod3.StationaryActualGlobalThetaClosed

/-! The same physical section map in every overlap produces the
same pulled-back two-form. The section can be any actual smooth
immersion into the exterior; none of the 3D component or
derivative compatibility is assumed as a second unrelated field. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

structure RestActualSpatialSectionCoordinates (A : ActualSpatialMetricAtlas Y) (ι : Y→M) (D : Set M) where
  anchor : Y→M
  ambient : ∀ p x,x∈(A.chart p).source→ι x∈(extChartAt STModel (anchor p)).source
  image : MapsTo ι Set.univ D
  smooth : ∀ p,ContDiffOn ℝ ∞
    (fun y=>extChartAt STModel (anchor p) (ι ((A.chart p).symm y))) (A.chart p).target

def RestActualSpatialSectionCoordinates.read {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) (p : Y) (y : SpaceModel) : SpaceTimeModel :=
  extChartAt STModel (P.anchor p) (ι ((A.chart p).symm y))

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem RestActualSpatialSectionCoordinates.read_on_source
    {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) {p x : Y} (hx : x∈(A.chart p).source) :
    P.read p (A.chart p x)=extChartAt STModel (P.anchor p) (ι x) := by
  rw [RestActualSpatialSectionCoordinates.read,(A.chart p).left_inv hx]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem RestActualSpatialSectionCoordinates.read_mem
    {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) {p : Y} {y : SpaceModel}
    (hy : y∈(A.chart p).target) :
    P.read p y∈(extChartAt STModel (P.anchor p)).target ∩
      (extChartAt STModel (P.anchor p)).symm ⁻¹' D := by
  let e := extChartAt STModel (P.anchor p)
  have H := P.ambient p ((A.chart p).symm y) ((A.chart p).map_target hy)
  refine ⟨e.map_source H,?_⟩
  change e.symm (e (ι ((A.chart p).symm y)))∈D
  rw [e.left_inv H]
  exact P.image (mem_univ _)

theorem RestActualSpatialSectionCoordinates.true_overlap_chain
    {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) (p q x : Y)
    (hx : x∈(A.chart p).source∩(A.chart q).source) :
    let y := A.chart p x
    let z := A.chart q x
    let e := extChartAt STModel (P.anchor p)
    let f := extChartAt STModel (P.anchor q)
    fderiv ℝ (P.read p) y=((fderiv ℝ (e ∘ f.symm) (P.read q z)).comp
      (fderiv ℝ (P.read q) z)).comp (fderiv ℝ (A.transition p q) y) := by
  let g := A.chart p
  let h := A.chart q
  let y := g x
  let z := h x
  let e := extChartAt STModel (P.anchor p)
  let f := extChartAt STModel (P.anchor q)
  let F := e ∘ f.symm
  let J := A.transition p q
  have Z : J y=z := A.transition_reads hx.1
  have FX := actualTransition_contDiffAt_two (P.ambient q x hx.2) (P.ambient p x hx.1)
  have Fr : DifferentiableAt ℝ F (P.read q z) := by
    rw [P.read_on_source hx.2]
    exact FX.differentiableAt (by decide)
  have Pq : DifferentiableAt ℝ (P.read q) z :=
    (((P.smooth q) z (h.map_source hx.2)).contDiffAt (h.open_target.mem_nhds (h.map_source hx.2))).differentiableAt (by simp)
  have K := (Fr.hasFDerivAt.comp z Pq.hasFDerivAt)
  have J' := (A.transitionDiff p q x hx).hasFDerivAt
  change HasFDerivAt J (fderiv ℝ J y) y at J'
  have K' : HasFDerivAt (F ∘ P.read q) ((fderiv ℝ F (P.read q z)).comp (fderiv ℝ (P.read q) z)) (J y) := Z.symm ▸ K
  have d := K'.comp y J'
  have loc : P.read p =ᶠ[𝓝 y] ((F ∘ P.read q) ∘ J) := by
    let K := g.target ∩ g.symm ⁻¹' h.source
    have Ko : IsOpen K := g.symm.continuousOn.isOpen_inter_preimage g.open_target h.open_source
    have ky : y∈K := ⟨g.map_source hx.1,by change g.symm (g x)∈h.source; rw [g.left_inv hx.1]; exact hx.2⟩
    filter_upwards [Ko.mem_nhds ky] with w hw
    let u := g.symm w
    have hs : u∈h.source := hw.2
    have A := P.ambient q u hs
    change e (ι u)=e (f.symm (f (ι (h.symm (h u)))))
    rw [h.left_inv hs,f.left_inv A]
  exact (d.congr_of_eventuallyEq loc).fderiv

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem RestActualSpatialSectionCoordinates.form_smooth
    {A : ActualSpatialMetricAtlas Y} {ι : Y→M} {D : Set M}
    (P : RestActualSpatialSectionCoordinates A ι D) (B : MetricField M)
    (hB : ∀ p i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B p z i j)
      ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' D))
    (p : Y) (i j : Ix3) :
    ContDiffOn ℝ ∞ (fun z=>restMassActualSpatialPullTwo (P.read p) (coordTensor B (P.anchor p)) z i j)
      (A.chart p).target := by
  let U := (A.chart p).target
  let R := P.read p
  let F := coordTensor B (P.anchor p)
  have rC : ContDiffOn ℝ ∞ R U := P.smooth p
  have rJ : ContDiffOn ℝ ∞ (fderiv ℝ R) U := rC.fderiv_of_isOpen (A.chart p).open_target (by simp)
  have C (a : Ix4) (k : Ix3) : ContDiffOn ℝ ∞ (fun z=>fderiv ℝ R z (endUnitAxis k) a) U :=
    (axisRead a).contDiff.comp_contDiffOn (rJ.clm_apply contDiffOn_const)
  have fC (a b : Ix4) : ContDiffOn ℝ ∞ (fun z=>F (R z) a b) U :=
    (hB (P.anchor p) a b).comp rC (fun _ hz=>P.read_mem hz)
  have U' : ContDiffOn ℝ ∞
      (fun z=>∑ a : Ix4,∑ b : Ix4,F (R z) a b*(fderiv ℝ R z (endUnitAxis i) a*fderiv ℝ R z (endUnitAxis j) b)) U := by
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    exact (fC a b).mul ((C a i).mul (C b j))
  refine U'.congr ?_
  intro z hz
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian R F z
    (((rC z hz).contDiffAt ((A.chart p).open_target.mem_nhds hz)).differentiableAt (by simp)),chartB_eval]

#print axioms RestActualSpatialSectionCoordinates.read_mem
#print axioms RestActualSpatialSectionCoordinates.true_overlap_chain
#print axioms RestActualSpatialSectionCoordinates.form_smooth
end
end EMClassification.Tod3.RestHarmonic
