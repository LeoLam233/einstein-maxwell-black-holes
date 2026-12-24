import DOC_ACTUAL_FLOWBOX_JOINT_DERIVATIVE
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The mixed time derivative of the Jacobian of the original spacetime flow.
No identification by a separately written asymptotic generator is needed. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section

theorem writtenFlowSpatialJacobian_hasDerivAt
    (G : ℝ × SpaceTimeModel → SpaceTimeModel) (x u : SpaceTimeModel)
    (hG : ContDiffAt ℝ 2 G ((0 : ℝ), x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ G (t,x) (0,u))
      (fderiv ℝ (fun y : SpaceTimeModel => fderiv ℝ G (0,y) (1,0)) x u) 0 := by
  let E := SpaceTimeModel
  let w : ℝ × E := (1,0)
  let v : ℝ × E := (0,u)
  let L := fderiv ℝ (fderiv ℝ G) ((0:ℝ),x)
  have hC : ContDiffAt ℝ 1 (fderiv ℝ G) ((0:ℝ),x) := hG.fderiv_right (m:=1) (by decide)
  have hD := hC.differentiableAt one_ne_zero
  have hE (a : ℝ × E) : HasFDerivAt (fun b => fderiv ℝ G b a)
      ((ContinuousLinearMap.apply ℝ E a).comp L) ((0:ℝ),x) :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp _ hD.hasFDerivAt
  have haxis := (hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).prodMk (hasFDerivAt_const (𝕜:=ℝ) x (0:ℝ))
  have hspace := (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have ht := ((hE v).comp (0:ℝ) haxis).hasDerivAt
  have hs := congrArg (fun D : E →L[ℝ] E => D u) ((hE w).comp x hspace).fderiv
  have hts : HasDerivAt (fun t : ℝ => fderiv ℝ G (t,x) (0,u)) (L w v) 0 := by
    exact ht
  have hss : fderiv ℝ (fun y : E => fderiv ℝ G (0,y) (1,0)) x u = L v w := hs
  rw [hss]
  have hsym : L w v = L v w := (hG.isSymmSndFDerivAt (by simp)) w v
  rwa [←hsym]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem stationaryWritten_contDiffOn_two (φ : StationaryFlow M)
    (hφ : ContMDiff (RModel.prod STModel) STModel 2 (fun a : ℝ × M => φ.eval a.1 a.2))
    (p : M) (U : Set (ℝ × SpaceTimeModel))
    (he : ∀ a ∈ U, a.2 ∈ (extChartAt STModel p).target)
    (hd : ∀ a ∈ U, φ.eval a.1 ((extChartAt STModel p).symm a.2) ∈ (chartAt SpaceTimeModel p).source) :
    ContDiffOn ℝ 2 (fun a : ℝ × SpaceTimeModel =>
      extChartAt STModel p (φ.eval a.1 ((extChartAt STModel p).symm a.2))) U := by
  let e := extChartAt STModel p
  have hf : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) RModel 2 (fun a : ℝ × SpaceTimeModel => a.1) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) 2
      (fun a : ℝ × SpaceTimeModel => a.2) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
  have hei : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel 2 e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hcoord : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) (RModel.prod STModel)
      2 (fun a : ℝ × SpaceTimeModel => (a.1,e.symm a.2)) U := hf.prodMk (hei.comp hs he)
  have hgall : ContMDiffOn (RModel.prod STModel) STModel 2
      (fun a : ℝ × M => φ.eval a.1 a.2) Set.univ := hφ.contMDiffOn
  have h11 : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) STModel 2
      (fun a : ℝ × SpaceTimeModel => φ.eval a.1 (e.symm a.2)) U :=
    hgall.comp hcoord (by intro a _; exact Set.mem_univ _)
  have htgt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 2 e (chartAt SpaceTimeModel p).source :=
    contMDiffOn_extChartAt
  exact contMDiffOn_iff_contDiffOn.mp (htgt.comp h11 hd)

theorem actualWrittenFlow_contDiffAt_two
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    ContDiffAt ℝ 2 (fun a : ℝ × SpaceTimeModel =>
      extChartAt STModel p (H.flow.eval a.1 ((extChartAt STModel p).symm a.2))) ((0:ℝ), x) := by
  let e := extChartAt STModel p
  let Ψ : ℝ × SpaceTimeModel → M := fun a => H.flow.eval a.1 (e.symm a.2)
  let B : Set (ℝ × SpaceTimeModel) := univ ×ˢ e.target
  let U : Set (ℝ × SpaceTimeModel) := B ∩ Ψ ⁻¹' e.source
  have hB : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target p)
  have hΨ : ContinuousOn Ψ B := by
    have he : ContinuousOn (fun a : ℝ × SpaceTimeModel => e.symm a.2) B :=
      (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ ha => ha.2)
    exact H.flow_smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk he)
  have hU : IsOpen U := hΨ.isOpen_inter_preimage hB (isOpen_extChartAt_source p)
  have h0 : ((0:ℝ),x) ∈ U := by
    refine ⟨⟨mem_univ _,hx⟩,?_⟩
    change H.flow.eval 0 (e.symm x) ∈ e.source
    rw [H.flow.zero]
    exact e.map_target hx
  have hsm : ContDiffOn ℝ 2 (fun a : ℝ × SpaceTimeModel => e (Ψ a)) U := by
    refine stationaryWritten_contDiffOn_two H.flow (H.flow_smooth.of_le (by simp)) p U
      (fun _ ha => ha.1.2) ?_
    intro a ha
    have hm : Ψ a ∈ e.source := ha.2
    simpa only [Ψ,e,extChartAt_source] using hm
  exact hsm.contDiffAt (hU.mem_nhds h0)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.writtenFlowSpatialJacobian_hasDerivAt
#print axioms EMClassification.Tod4.stationaryWritten_contDiffOn_two
#print axioms EMClassification.Tod4.actualWrittenFlow_contDiffAt_two
