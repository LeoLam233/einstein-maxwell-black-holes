import TOD6_OTHER_END_ACTUAL_THE_TRUE_PHYSICAL_TRANSVERSE_EXPONENTIAL_OF_ANY_ADMITTED_WHOLE_NORMAL_SEGMENT_HAS_ITS_ORIGINAL_UNSCALED_AFFINE_GEODESIC_AND_INITIAL_VELOCITY_ON_THAT_VERY_HEIGHT_INTERVAL_R2
import TOD6_OTHER_END_ACTUAL_ONE_ORIGINAL_CHART_CAN_BE_CHOSEN_FOR_EACH_COMPACT_INCOMING_LABEL_BEFORE_ALL_OFFSETS_SO_ITS_ENTIRE_RADIAL_INTERVAL_HAS_A_SHARED_POINTWISE_PRICE_INSIDE_THE_SAME_CHART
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




theorem ClassificationInput.other_end_actual_a_compact_family_of_original_normal_phases_has_uniform_signed_affine_exp_flights_in_a_finite_true_atlas
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (b:P→M) (hb:Continuous b) (N:(y:P)→TVec (b y))
    (hN:∀ x:P,ContinuousAt (fun y:P => chartForward (b x) (b y) (N y)) x):
    ∃ I:Finset P,∃ d>0,∀ y:P,∃ x∈I,∃ c:ℝ→GeodesicState,
      let j:=b x
      TrueGeodesicArc (coordTensor H.g j) (extChartAt STModel j).target c (Icc (-d) d) ∧ c 0=phaseIn j (b y,N y) ∧
      ∀ r∈Icc (-d) d,H.actualExpBase (b y,r • N y)∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (H.actualExpBase (b y,r • N y))=(c r).1 := by
  classical
  let e:=fun x:P => extChartAt STModel (b x)
  have hA(x:P):Nonempty (ActualChartIVP (coordTensor H.g (b x)) (e x).target ((e x) (b x))):=
    actualChartIVP_exists H.g H.g_smooth H.lorentz (b x) (e x).target (isOpen_extChartAt_target _) (Subset.refl _) ((e x) (b x)) ((e x).map_source (mem_extChartAt_source _))
  let A:=fun x:P => Classical.choice (hA x)
  let R:=fun (x:P) (z:ℝ×P) => b z.2∈(e x).source ∧ phaseIn (b x) (b z.2,z.1 • N z.2)∈(A x).domain
  have Hloc(x:P):∃ C:ℝ,0≤C ∧ ∀ᶠ z:ℝ×P in 𝓝 (0,x),R x z ∧ |(0:ℝ)|≤C:=by
    let j:=b x
    let z₀:ℝ×P:=(0,x)
    let χ:=fun z:ℝ×P => ((e x) (b z.2),z.1 • chartForward j (b z.2) (N z.2))
    have hs:b x∈(e x).source:=mem_extChartAt_source _
    have he:= (continuousOn_extChartAt j).continuousAt ((isOpen_extChartAt_source j).mem_nhds hs)
    have hC:ContinuousAt χ z₀:=(he.comp (f:=b ∘ Prod.snd) (hb.comp continuous_snd).continuousAt).prodMk
      (continuous_fst.continuousAt.smul (ContinuousAt.comp (g:=fun y:P => chartForward j (b y) (N y)) (f:=Prod.snd) (hN x) (continuous_snd.continuousAt (x:=z₀))))
    have hd:χ z₀∈(A x).domain:=by
      change ((e x) (b x),(0:ℝ) • chartForward j (b x) (N x))∈(A x).domain
      rw [zero_smul];exact (A x).domain_mem
    have hSrc:∀ᶠ z:ℝ×P in 𝓝 z₀,b z.2∈(e x).source:=(hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hs)
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [hSrc,hC.preimage_mem_nhds ((A x).domain_open.mem_nhds hd)] with z hz hχ
    have heq:phaseIn j (b z.2,z.1 • N z.2)=χ z:=by
      apply Prod.ext
      · rfl
      · change chartForward j (b z.2) (z.1 • N z.2)=z.1 • chartForward j (b z.2) (N z.2)
        exact (chartForward j (b z.2)).map_smul z.1 (N z.2)
    exact ⟨⟨hz,heq.symm ▸ hχ⟩,by simp⟩
  obtain ⟨I,δ,_,hδ,_,hf⟩:=horizon_actual_fixed_mark_chooses_one_of_finitely_many_original_charts_before_all_offsets_and_derivative_bounds
    (fun (_:P) (_:ℝ×P) => (0:ℝ)) R Hloc
  let d:=δ/2
  have hd:0<d:=half_pos hδ
  have hdδ:d<δ:=half_lt_self hδ
  refine ⟨I,d,hd,?_⟩
  intro y
  obtain ⟨x,hx,hD⟩:=hf y
  have hz:‖(0:ℝ)‖<δ:=by simpa only [norm_zero] using hδ
  refine ⟨x,hx,?_⟩
  exact H.other_end_actual_every_admitted_normal_segment_of_the_second_exponential_owns_a_written_affine_geodesic_in_its_real_unscaled_height
    (b x) (b y) (N y) (hD 0 hz).1.1 (A x) d hd (fun r hr => (hD r (by rw [Real.norm_eq_abs];exact hr.trans_lt hdδ)).1.2)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_a_compact_family_of_original_normal_phases_has_uniform_signed_affine_exp_flights_in_a_finite_true_atlas
