import TOD6_OTHER_END_ACTUAL_THE_TRUE_POSITIVE_HEIGHT_RADIAL_COLUMN_OF_THE_PHYSICAL_SECOND_EXPONENTIAL_STAYS_PAST_NULL_WITH_RESPECT_TO_THE_SAME_ORIGINAL_TIME_DIRECTION_AT_EVERY_INTERIOR_HEIGHT_OF_ITS_AFFINE_FLIGHT
import TOD6_OTHER_END_ACTUAL_ON_A_COMMON_REAL_ORDINARY_TUBE_THE_INTRINSIC_RADIAL_RADIAL_METRIC_HAS_A_GENUINE_FOUR_PARAMETER_ZERO_GERM_AT_EVERY_GENERATOR_TIME_AND_HEIGHT_NOT_JUST_ZERO_ALONG_ONE_GEODESIC_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_RAW_ORDINARY_NULL_ORBITS_OWN_THEIR_CANONICAL_TUBE_TRUE_DOC_HALF_AND_UNIFORM_STATIONARY_SQUARE_BARRIER_AT_ALL_REAL_TIMES_TOGETHER_WITH_THEIR_ORIGINAL_AFFINE_CLOCK_AND_DISK_RATE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.OwnsTrueAllTimePastRadialSide {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ δ>0,∀ z:P,∀ s:ℝ,∀ r:ℝ,0≤r → ∀ a:ℝ×ℝ,‖(r,a)‖<δ →
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let x:OriginalGeneratorTubeParameters:=(r,(a,s))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    0<H.g (Ψ x) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x n) (H.timeDirection (Ψ x))

theorem ClassificationInput.other_end_actual_true_radial_column_has_positive_original_time_pairing_at_every_real_orbit_time_on_one_common_positive_height_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hF:H.OwnsActualSecondStageRadialFlights γ L W E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):H.OwnsTrueAllTimePastRadialSide γ L W E:=by
  obtain ⟨R,d,hR',hd,hFlight⟩:=hF
  obtain ⟨I,η,_,_,hη,_,_,hAt⟩:=hA
  obtain ⟨ν,hν,hN'⟩:=hN
  let δ:=min (min R d) (min η ν)
  have hδ:0<δ:=lt_min (lt_min hR' hd) (lt_min hη hν)
  refine ⟨δ,hδ,?_⟩
  intro z s r hr a hw
  have hm:max |r| ‖a‖<δ:=by simpa only [Prod.norm_def,Real.norm_eq_abs] using hw
  have ha':‖a‖<R:=(max_lt_iff.mp hm).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr':|r|<d:=(max_lt_iff.mp hm).1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη':‖(r,a)‖<η:=hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hν':‖a‖<ν:=(max_lt_iff.mp hm).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let y:=σ z s
  let Ψ:=fun z:P => H.originalMarkedOrbitTube (γ z) L W (E z)
  let b:=H.originalMarkedOrbitDisk (γ y) (E y) a 0
  let N:=H.originalMarkedOrbitTransverse (γ y) L W (E y) (a,0)
  have he(t:ℝ):Ψ z (t,(a,s))=Ψ y (t,(a,0)):=by
    have hg:=H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
      (γ z s) L W (γ z) (γ y) (hγ z) (hγ y) (E z) (E y) s 0 (hR z s).1 (hR z s).2 (mem_extChartAt_source _)
      (hDyn z (γ z s)) (fun v hv=>(hDyn y (γ z s) v hv).1)
    simpa only [add_zero] using hg.self_of_nhds t a
  obtain ⟨j,c,hc,hi,hline⟩:=hFlight y a ha'.le
  have h0:(0:ℝ)∈Icc (-d) d:=⟨neg_nonpos.mpr hd.le,hd.le⟩
  have h0b:Ψ y (0,(a,0))=b:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk (γ y) L W (E y) a 0
  have hj:b∈(extChartAt STModel j).source:=(congrArg (fun q:M=>q∈(extChartAt STModel j).source) h0b).mp (hline 0 h0).1
  have hLine(t:ℝ)(ht:t∈Icc (-d) d):Ψ z (t,(a,s))∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (Ψ z (t,(a,s)))=(c t).1:=by
    rw [he t];exact hline t ht
  obtain ⟨i,_,hS,_⟩:=hAt (r,a) hη' z s
  obtain ⟨_,_,_,_,_,_,hn,hp⟩:=hN' a hν' y 0
  exact H.other_end_actual_past_directed_null_transverse_of_the_second_exponential_stays_past_in_the_original_time_direction_at_each_positive_interior_height_of_its_written_flight
    (Ψ z) a s r d j (γ i 0) b N hj hn hd c hc hi hLine hr' hr hp hS.1 hS.2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_radial_column_has_positive_original_time_pairing_at_every_real_orbit_time_on_one_common_positive_height_disk
