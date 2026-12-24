import DOC_SET_GEOMETRY_R2
import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import Mathlib.Analysis.Convex.Topology
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- At every original-label point in the cut component a small actual
Euclidean ball maps into that SAME component. This justifies using its
nonselected-end intersection as an open set in Cartesian coordinates. -/
theorem ClassificationInput.other_end_original_cut_component_preimage_is_open
    (H : ClassificationInput (M:=M) (S:=S))
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) :
    IsOpen {x : SpaceModel | A.R₀ < ‖x‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = A.ι x} := by
  classical
  let O : Set SpaceModel := {x | A.R₀ < ‖x‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hA : ContinuousOn A.ι O := A.smooth.continuousOn
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,p,hp,hEq⟩
  have hAt : ContinuousAt A.ι x := hA.continuousAt (hO.mem_nhds hx)
  have hxOut : A.ι x ∈ H.outside := hEq ▸ p.property
  have hOut : IsOpen H.outside := H.actualOutside_isOpen
  have hNear : O ∩ A.ι ⁻¹' H.outside ∈ 𝓝 x :=
    inter_mem (hO.mem_nhds hx) (hAt.tendsto (hOut.mem_nhds hxOut))
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hNear
  let B := Metric.ball x r
  have hxB : x ∈ B := mem_ball_self hr
  let f : B → H.outside := fun u => ⟨A.ι u.val,(hrB u.property).2⟩
  have hSub : B ⊆ O := fun _ hu => (hrB hu).1
  have hf₀ : Continuous (fun u : B => A.ι u.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hA.mono hSub)
  have hf : Continuous f := hf₀.subtype_mk _
  have hB : IsPreconnected B := (convex_ball x r).isPreconnected
  let _ : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB
  let K := range f
  have hK : IsPreconnected K := isPreconnected_range hf
  have hpK : p ∈ K := ⟨⟨x,hxB⟩,Subtype.ext hEq.symm⟩
  have hKC : K ⊆ H.cutInExterior := by
    rintro _ ⟨u,rfl⟩
    exact ⟨A.cutChart u.val,(A.sameCut (hSub u.property)).symm⟩
  have hp' : K ⊆ connectedComponentIn H.cutInExterior p :=
    hK.subset_connectedComponentIn hpK hKC
  have hCC : connectedComponentIn H.cutInExterior p = H.cutComponent x₀ :=
    (connectedComponentIn_eq hp).symm
  refine mem_of_superset (Metric.ball_mem_nhds x hr) ?_
  intro u hu
  let u' : B := ⟨u,hu⟩
  have hfu : f u' ∈ connectedComponentIn H.cutInExterior p := hp' (mem_range_self u')
  rw [hCC] at hfu
  exact ⟨hSub hu,f u',hfu,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_original_cut_component_preimage_is_open


