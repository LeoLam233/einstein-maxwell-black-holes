import TOD4_S1_ACTUAL_ORIGINAL_CUT_RANGE_NATIVE_EXACT_R3
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CUT_COMPONENT_PREIMAGE_OPEN_R2

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- At an actual interior point of the distinguished component,
the complete inherited cut germ is the germ of that component.
An original remote branch of a different component cannot enter
this written chart. -/
theorem ClassificationInput.actualS1_distinguished_cut_component_same_native_germ
    (H : ClassificationInput (M:=M) (S:=S)) (a p : H.outside)
    (P : p∈H.cutComponent a) :
    ∀ᶠ y in 𝓝 p, (y∈H.cutComponent a ↔ y.val∈range H.cut.inclusion) := by
  have pC : p∈H.cutInExterior := connectedComponentIn_subset _ _ P
  obtain ⟨x,X⟩ := pC
  let e := extChartAt CutModel x
  let q : SpaceModel→M := H.cut.inclusion ∘ e.symm
  have xE : x∈e.source := mem_extChartAt_source x
  have eX : e x∈e.target := e.map_source xE
  have qE : q (e x)=p.val := by
    change H.cut.inclusion (e.symm (e x))=p.val
    rwa [e.left_inv xE]
  have qC : ContinuousOn q e.target :=
    H.cut.embedding.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  have qo : IsOpen H.outside := H.actualOutside_isOpen
  have zN : e.target∩q⁻¹' H.outside∈𝓝 (e x) := by
    refine inter_mem ((isOpen_extChartAt_target x).mem_nhds eX) ?_
    exact (qC.continuousAt ((isOpen_extChartAt_target x).mem_nhds eX)).tendsto
      (qo.mem_nhds (qE.symm ▸ p.property))
  obtain ⟨r,r0,BR⟩ := Metric.mem_nhds_iff.mp zN
  let B := ball (e x) r
  let W := e.source ∩ e⁻¹' B
  have Wo : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem ((isOpen_extChartAt_source x).mem_nhds hw.1)
      (((continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds hw.1)).tendsto
        (isOpen_ball.mem_nhds hw.2))
  have xW : x∈W := ⟨xE,mem_ball_self r0⟩
  obtain ⟨U,Uo,HU⟩ := H.cut.embedding.isInducing.isOpen_iff.mp Wo
  have pU : p.val∈U := by
    rw [←X]
    change x∈H.cut.inclusion ⁻¹' U
    rwa [HU]
  let f : B→H.outside := fun y=>⟨q y.val,(BR y.property).2⟩
  have fC₀ : Continuous (fun y : B=>q y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (qC.mono (fun _ Y=>(BR Y).1))
  have fC : Continuous f := fC₀.subtype_mk _
  let _ : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  have Ip : p∈range f := ⟨⟨e x,mem_ball_self r0⟩,Subtype.ext qE⟩
  have IC : range f⊆H.cutInExterior := by
    rintro _ ⟨y,rfl⟩
    exact ⟨e.symm y.val,rfl⟩
  have IS := (isPreconnected_range fC).subset_connectedComponentIn Ip IC
  have A : connectedComponentIn H.cutInExterior p = H.cutComponent a :=
    (connectedComponentIn_eq P).symm
  have E : ∀ᶠ y in 𝓝 p,y.val∈U :=
    continuous_subtype_val.continuousAt.tendsto.eventually (Uo.eventually_mem pU)
  filter_upwards [E] with y Y
  constructor
  · exact fun Yc=>connectedComponentIn_subset H.cutInExterior a Yc
  · rintro ⟨z,Z⟩
    have zU : z∈H.cut.inclusion⁻¹' U := by change H.cut.inclusion z∈U; rwa [Z]
    rw [HU] at zU
    have qz : f ⟨e z,zU.2⟩=y := by
      apply Subtype.ext
      change H.cut.inclusion (e.symm (e z))=y.val
      rwa [e.left_inv zU.1]
    exact A ▸ IS (show y∈range f from ⟨⟨e z,zU.2⟩,qz⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_distinguished_cut_component_same_native_germ