import TOD6_ACTUAL_FINITE_CAP_ASSEMBLY_R2
import TOD6_ACTUAL_LOCAL_GRAPH_FLUX_R2
import TOD6_ACTUAL_LOCAL_OFF_FLUX_R2
import NULL_AREA_ACTUAL_COMPACT_PARTITION
import TOD6_ACTUAL_ORIENTED_GRAPHBOX
import TOD6_ACTUAL_SPHERE_LABEL_PARTITION

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- C30R finite-time null-area upper bound, for the actual
chronological past of the finite sphere and actual physical wave.
Only the verified original good sphere and open ray region are used. -/
theorem actualNullAreaDistribution_finite_cap {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a₀ : ActualEndUnitSphere) (hU : IsOpen (H.rayRegion R))
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ H.rayRegion R) (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    H.actualNullAreaDistribution (H.spherePast hR t) φ ∈
      Icc (0:ℝ) ((H.actualSphereArea hs a₀) univ).toReal := by
  classical
  let P := H.spherePast hR t
  let U := H.rayRegion R
  let _ : IsManifold STModel 1 M := inferInstance
  obtain ⟨a,C,K,hCd,hCov,hCell⟩ := nullArea_actualSphereLabelPartition a₀
  have hP : IsOpen P := H.upperPast_open _
  have hPast {x y : M} (hy : y ∈ P) (hxy : Chronological H.g H.timeDirection x y) : x ∈ P := by
    obtain ⟨p,hp,hyp⟩ := hy
    exact ⟨p,hp,hxy.trans hyp⟩
  have hLocal (q : tsupport φ) :
      ∃ W : Set M, IsOpen W ∧ q.val ∈ W ∧
        ∀ w : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ w → HasCompactSupport w →
          tsupport w ⊆ W → H.ActualCutoffFluxLabels hR x₀ t a C W w φ := by
    have hqU : q.val ∈ U := hSupp q.property
    by_cases hq : q.val ∈ frontier P
    · obtain ⟨L,r,hr,d,hd,k,b,hb,hB,hO,hp,hMap,_,hRead,hFr,hV⟩ :=
        nullArea_actual_oriented_graphBox H.g H.g_smooth H.lorentz H.timeDirection
          H.direction_continuous H.timelike_direction hP hPast hq
      let e := extChartAt STModel q.val
      let z₀ := e q.val
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun y : ℝ × SpaceModel => e.symm (z₀+L (J y))
      let A := Ioo (-d) d ×ˢ Metric.ball (0 : SpaceModel) r
      let W := (Φ '' A) ∩ U
      have hAo : IsOpen A := isOpen_Ioo.prod isOpen_ball
      have hWo : IsOpen W := hO.inter hU
      refine ⟨W,hWo,⟨hp,hqU⟩,?_⟩
      intro w hw hwK hwS
      exact H.actualCutoffFluxLabels_at_graph (x₀:=x₀) hs a C
        (fun n => (hCell n).2.1.trans (hCell n).2.2.2) (fun n => (hCell n).1)
        hCd hCov q.val z₀ L hAo hWo.measurableSet inter_subset_right hb hB
        ⟨inter_subset_left,fun y hy => hMap hy,hFr,hV⟩ hRead hw hφ hwK hwS
    · let e := extChartAt STModel q.val
      have hqS : q.val ∈ e.source := mem_extChartAt_source q.val
      by_cases hp : q.val ∈ P
      · let W := e.source ∩ P
        have hWo : IsOpen W := (isOpen_extChartAt_source _).inter hP
        have hNo : Disjoint W (frontier P) := Set.disjoint_left.mpr (fun x hx hn =>
          hn.2 (hP.interior_eq.symm ▸ hx.2))
        refine ⟨W,hWo,⟨hqS,hp⟩,?_⟩
        intro w hw hwK hwS
        exact H.actualCutoffFluxLabels_off_graph (x₀:=x₀) hs a C q.val inter_subset_left hNo
          (Or.inl inter_subset_right) hw hφ hwK hwS
      · let W := e.source ∩ (closure P)ᶜ
        have hWo : IsOpen W := (isOpen_extChartAt_source _).inter isClosed_closure.isOpen_compl
        have hNo : Disjoint W (frontier P) := Set.disjoint_left.mpr (fun _ hx hn => hx.2 hn.1)
        have hOut : Disjoint W P := Set.disjoint_left.mpr (fun _ hx hn => hx.2 (subset_closure hn))
        have hqCl : q.val ∉ closure P := fun hc => hq ⟨hc,fun hi => hp (interior_subset hi)⟩
        refine ⟨W,hWo,⟨hqS,hqCl⟩,?_⟩
        intro w hw hwK hwS
        exact H.actualCutoffFluxLabels_off_graph (x₀:=x₀) hs a C q.val inter_subset_left hNo
          (Or.inr hOut) hw hφ hwK hwS
  choose W hWo hWp hWL using hLocal
  obtain ⟨w,s,hw,hPart⟩ := H.actualCompact_partition hK W hWo hWp
  exact H.actualNullAreaDistribution_finite_cap_of_local (x₀:=x₀) hs a₀ a C K hCd hCov hCell hφ
    (subset_closure.trans hSupp) hRange s w W (fun i hi => ⟨(hw i hi).1,(hw i hi).2.1⟩)
    (fun i _ => (hWo i).measurableSet) (fun i hi => subset_closure.trans (hw i hi).2.2.1) hPart
    (fun i hi => hWL i (w i) (hw i hi).1 (hw i hi).2.1 (hw i hi).2.2.1)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_finite_cap
