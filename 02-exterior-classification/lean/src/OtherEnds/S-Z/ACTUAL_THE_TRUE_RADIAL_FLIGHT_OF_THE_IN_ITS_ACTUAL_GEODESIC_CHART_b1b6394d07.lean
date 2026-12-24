import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_PAYS_AFFINE_SLOT_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_AFFINE_SEGMENT_R3
import TOD6_OTHER_END_ACTUAL_A_TRUE_TUBE_THAT_IS_TWICE_DIFFERENTIABLE_IN_ONE_PHYSICAL_CHART_HAS_A_SOURCE_GERM_AND_THE_SAME_TWO_REGULAR_DERIVATIVES_IN_EVERY_OTHER_PHYSICAL_CHART_CONTAINING_THE_EVENT
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



theorem ClassificationInput.other_end_actual_genuine_second_exponential_geodesic_pays_zero_native_affine_acceleration_at_every_interior_displaced_height_in_its_written_flight_chart
    (H:ClassificationInput (M:=M) (S:=S)) (F:OriginalGeneratorTubeParameters→M) (a:ℝ×ℝ) (s r d:ℝ) (j p:M)
    (c:ℝ→GeodesicState) (hc:TrueGeodesicArc (coordTensor H.g j) (extChartAt STModel j).target c (Icc (-d) d))
    (hLine:∀ t∈Icc (-d) d,F (t,(a,s))∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (F (t,(a,s)))=(c t).1) (hr:|r|<d) :
    let q:OriginalGeneratorTubeParameters:=(r,(a,s))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    (∀ᶠ x in 𝓝 q,F x∈(extChartAt STModel p).source) → ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ F) q →
      immersionA (coordTensor H.g j) ((extChartAt STModel j) ∘ F) q n=0 := by
  dsimp only
  intro hS hD
  let e:=extChartAt STModel j
  let q:OriginalGeneratorTubeParameters:=(r,(a,s))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let T:=fun u:ℝ => q+u • n
  let B:=e ∘ F
  have hrs:r∈Ioo (-d) d:=abs_lt.mp hr
  have br:r∈Icc (-d) d:=⟨hrs.1.le,hrs.2.le⟩
  obtain ⟨_,hb⟩:=other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event F q p j hS hD (hLine r br).1
  have h0:T 0=q:=by simp [T]
  have hT:Continuous T:=continuous_const.add (continuous_id.smul continuous_const)
  have ht:Tendsto T (𝓝 0) (𝓝 q):=h0 ▸ (hT.continuousAt (x:=(0:ℝ))).tendsto
  have ht₂:Tendsto (fun t:ℝ => r+t) (𝓝 0) (𝓝 r):=by
    have h : ContinuousAt (fun t:ℝ => r+t) (0:ℝ):=(continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using h.tendsto
  let D:Set ℝ:={u | r+u∈Ioo (-d) d ∧ DifferentiableAt ℝ B (T u)}
  have hB:ContDiffAt ℝ (1+1) B q:=hb
  have hE:D∈𝓝 0:=by
    filter_upwards [ht₂.eventually (isOpen_Ioo.mem_nhds hrs),ht.eventually (hB.eventually (by norm_num))] with t hp hp'
    exact ⟨hp,hp'.differentiableAt (by norm_num)⟩
  let U:=interior D
  have hu:(0:ℝ)∈U:=mem_interior_iff_mem_nhds.mpr hE
  have hsub(t:ℝ)(h:t∈U):r+t∈Icc (-d) d ∧ DifferentiableAt ℝ B (T t):=by
    obtain ⟨h₁,h₂⟩:=(show t∈D from interior_subset h)
    exact ⟨⟨h₁.1.le,h₁.2.le⟩,h₂⟩
  have hMap:MapsTo (fun t:ℝ => r+1*t) U (Icc (-d) d):=fun t h => by simpa only [one_mul] using (hsub t h).1
  have hArc:=trueGeodesicArc_affine_segment _ _ c _ U r 1 hc hMap
  have hLin(t:ℝ):T t=(r+t,(a,s)):=by
    change (r+t*(1:ℝ),(a+t • (0:ℝ×ℝ),s+t*(0:ℝ)))=(r+t,(a,s))
    simp
  apply horizon_actual_tube_radial_geodesic_pays_immersion_affine_slot _ B q n _ U isOpen_interior hu hArc hB _ (fun t h => (hsub t h).2)
  intro t ht
  change B (T t)=_
  rw [hLin]
  simpa only [B,comp_apply,geodesicStateScale_apply,one_mul] using (hLine (r+t) (hsub t ht).1).2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_genuine_second_exponential_geodesic_pays_zero_native_affine_acceleration_at_every_interior_displaced_height_in_its_written_flight_chart
