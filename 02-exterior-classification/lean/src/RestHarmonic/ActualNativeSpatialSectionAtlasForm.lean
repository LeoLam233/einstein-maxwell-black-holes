import integration_tod3.RestActualNativeSpatialSectionPull
import integration_tod3.RestActualOriginalKomarNative

/-! Put the restricted original form on the entire genuine
spatial atlas. It is smooth and closed in each coordinate
window by local ambient computations, with one overlap tensor
derived from the native manifold chain rule. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

structure RestActualNativeSection (A : ActualSpatialMetricAtlas Y) (D : Set M) where
  lift : Y→M
  image : MapsTo lift Set.univ D
  written : ∀ p,ContMDiffOn NativeSpaceModel STModel ∞
    (lift ∘ (A.chart p).symm) (A.chart p).target

def RestActualNativeSection.nativeForm {A : ActualSpatialMetricAtlas Y} {D : Set M}
    (P : RestActualNativeSection A D) (B : MetricField M) (p : Y) : SpatialCov2 :=
  restMassActualNativeSpatialSectionPull (P.lift ∘ (A.chart p).symm) B

theorem RestActualNativeSection.form_local
    {A : ActualSpatialMetricAtlas Y} {D : Set M}
    (P : RestActualNativeSection A D) (Do : IsOpen D) (B : MetricField M)
    (hB : ∀ a i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B a z i j)
      ((extChartAt STModel a).target ∩ (extChartAt STModel a).symm ⁻¹' D))
    (hClosed : ∀ a z,z∈((extChartAt STModel a).target ∩ (extChartAt STModel a).symm ⁻¹' D)→
      (coordTensor B a z).transpose= -coordTensor B a z ∧ exteriorDerivative (coordTensor B a) z=0)
    (p : Y) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    (∀ i j,ContDiffAt ℝ ∞ (fun y=>P.nativeForm B p y i j) x) ∧
      (∀ i j,P.nativeForm B p x i j= -P.nativeForm B p x j i) ∧
      (∑ i : Ix3,normCutSpatialPartial
        (fun y=>restActualSpatialCyclicDensity (P.nativeForm B p y) i) x i)=0 := by
  let s := P.lift ∘ (A.chart p).symm
  let a := s x
  let e := extChartAt STModel a
  let U := (A.chart p).target ∩ s ⁻¹' e.source
  let O := e.target ∩ e.symm ⁻¹' D
  let f := e ∘ s
  let F := coordTensor B a
  let G := restMassActualSpatialPullTwo f F
  have Uo : IsOpen U := (P.written p).continuousOn.isOpen_inter_preimage
    (A.chart p).open_target (isOpen_extChartAt_source a)
  have Oo : IsOpen O := (continuousOn_extChartAt_symm (I:=STModel) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) Do
  have X : x∈U := ⟨hx,mem_extChartAt_source a⟩
  have Hf : ContDiffOn ℝ ∞ f U := rest_mass_actual_native_section_true_written_Cinfty s
    (A.chart p).target a (P.written p)
  have map : MapsTo f U O := fun y hy=>⟨e.map_source hy.2,by
    change e.symm (e (s y))∈D
    rw [e.left_inv hy.2]
    exact P.image (mem_univ _)⟩
  have read (i j : Ix3) :
      (fun z=>P.nativeForm B p z i j)=ᶠ[𝓝 x](fun z=>G z i j) :=
    (Uo.eventually_mem X).mono (fun y hy=>
      rest_mass_actual_native_section_reads_in_any_ambient_chart s B y a
        ((P.written p y hy.1).contMDiffAt ((A.chart p).open_target.mem_nhds hy.1)) hy.2 i j)
  have sm (i j : Ix3) : ContDiffAt ℝ ∞ (fun y=>P.nativeForm B p y i j) x := by
    have R := rest_mass_actual_native_spatial_pull_smooth_plain f F U O Uo Hf map (hB a) i j
    exact (((R x X).contDiffAt (Uo.mem_nhds X)).congr_of_eventuallyEq (read i j))
  have alt := (hClosed a (f x) (map X)).1
  refine ⟨sm,?_,?_⟩
  · intro i j
    change B (s x) (mfderiv NativeSpaceModel STModel s x (endUnitAxis i))
      (mfderiv NativeSpaceModel STModel s x (endUnitAxis j))=_
    have fD : DifferentiableAt ℝ f x := ((Hf x X).contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
    have E (a b : Ix4) : F (f x) a b= -F (f x) b a :=
      congrArg (fun R : Matrix Ix4 Ix4 ℝ=>R b a) alt
    have Z : G x i j= -G x j i := by
      unfold G
      rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian f F x fD i j,
        rest_mass_actual_spatial_pull_two_reads_true_jacobian f F x fD j i,chartB_eval,chartB_eval]
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
      simp only [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by rw [E a b]; ring))
    exact (read i j).eq_of_nhds.trans (Z.trans (congrArg Neg.neg (read j i).eq_of_nhds.symm))
  · have D : MetricJetAt F (f x) := fun i j=>
      (((hB a i j) (f x) (map X)).contDiffAt (Oo.mem_nhds (map X))).differentiableAt (by simp)
    have C2 : ContDiffAt ℝ 2 f x := ((Hf x X).contDiffAt (Uo.mem_nhds X)).of_le (by simp)
    have C := rest_mass_actual_spatial_pull_commutes_closed_two_on_physical_section f F x C2 D alt
      (hClosed a (f x) (map X)).2
    convert C using 1
    apply Finset.sum_congr rfl
    intro i _
    unfold restActualSpatialCyclicDensity normCutSpatialPartial
    rw [(read (actualSpatialNext i) (actualSpatialPrev i)).fderiv_eq]

#print axioms RestActualNativeSection.form_local
end
end EMClassification.Tod3.RestHarmonic
