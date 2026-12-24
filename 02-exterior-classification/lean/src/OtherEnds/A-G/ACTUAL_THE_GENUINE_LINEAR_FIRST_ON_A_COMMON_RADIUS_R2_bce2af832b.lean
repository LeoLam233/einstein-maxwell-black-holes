import TOD6_OTHER_END_ACTUAL_TRUE_FIRST_SCREEN_SPATIAL_DERIVATIVES_ARE_CONTINUOUS_JOINTLY_OVER_ARBITRARY_TOPOLOGICAL_FRAME_FAMILIES_WITHOUT_DIFFERENTIATING_THE_FRAME_PARAMETER_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_native_first_screen_disk_differentiability_is_a_full_product_germ_over_every_continuous_marked_screen_pair
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (b:P→M) (hb:Continuous b) (U V:(y:P)→TVec (b y)) (x:P)
    (hU:ContinuousAt (fun y:P => chartForward (b x) (b y) (U y)) x)
    (hV:ContinuousAt (fun y:P => chartForward (b x) (b y) (V y)) x) :
    ∀ᶠ z:(ℝ×ℝ)×P in 𝓝 ((0:ℝ×ℝ),x),MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) STModel
      (fun w:ℝ×ℝ => H.actualExpBase (b z.2,w.1 • U z.2+w.2 • V z.2)) z.1 := by
  let p:=b x
  let e:=extChartAt STModel p
  let z₀:(ℝ×ℝ)×P:=(0,x)
  let π:(ℝ×ℝ)×P→P:=Prod.snd
  let u:=fun y:P => chartForward p (b y) (U y)
  let v:=fun y:P => chartForward p (b y) (V y)
  let χ:=fun z:(ℝ×ℝ)×P => (e (b z.2),z.1.1 • u z.2+z.1.2 • v z.2)
  have hs : b x∈e.source := mem_extChartAt_source p
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) (e (b x)) (e.map_source hs)
  have h0 : χ z₀∈A.domain := by
    change (e (b x),(0:ℝ) • u x+(0:ℝ) • v x)∈A.domain
    rw [zero_smul,zero_smul,add_zero]
    exact A.domain_mem
  have hx : ContinuousAt (b ∘ π) z₀ := hb.continuousAt.comp (f:=π) continuous_snd.continuousAt
  have hE : ContinuousAt e (b x) := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hs)
  have he : ContinuousAt (fun z:(ℝ×ℝ)×P => e (b z.2)) z₀ := hE.comp (f:=b ∘ π) hx
  have hu : ContinuousAt (u ∘ π) z₀ := hU.comp (f:=π) continuous_snd.continuousAt
  have hv : ContinuousAt (v ∘ π) z₀ := hV.comp (f:=π) continuous_snd.continuousAt
  have hA₁ : ContinuousAt (fun z:(ℝ×ℝ)×P => z.1.1) z₀ := continuous_fst.fst.continuousAt
  have hA₂ : ContinuousAt (fun z:(ℝ×ℝ)×P => z.1.2) z₀ := continuous_fst.snd.continuousAt
  have hc : ContinuousAt χ z₀ := he.prodMk ((hA₁.smul hu).add (hA₂.smul hv))
  filter_upwards [hc.preimage_mem_nhds (A.domain_open.mem_nhds h0),hx.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)] with z hz hSrc
  let D:(ℝ×ℝ)→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (U z.2)+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (V z.2)
  have hD (w:ℝ×ℝ) : D w=w.1 • U z.2+w.2 • V z.2 := rfl
  have hMap : phaseIn p (b z.2,D z.1)=χ z := by
    change (e (b z.2),chartForward p (b z.2) (D z.1))=
      (e (b z.2),z.1.1 • u z.2+z.1.2 • v z.2)
    apply congrArg (fun r:SpaceTimeModel => (e (b z.2),r))
    rw [hD,map_add,map_smul,map_smul]
  have hadm : phaseIn p (b z.2,D z.1)∈A.domain := (congrArg (fun a:GeodesicState => a∈A.domain) hMap).mpr hz
  exact (H.other_end_actual_every_admitted_native_linear_screen_has_its_true_spatial_derivative_in_the_geodesic_flow
    (b z.2) p D z.1 hSrc A hadm).1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_first_screen_disk_differentiability_is_a_full_product_germ_over_every_continuous_marked_screen_pair
