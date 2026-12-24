import C30RTod5TheSameActuallySolvedOldGraphHasOneNonpositiveUnweightedCartesianTestOnItsTwoTrueEqualOuterAnnuliR4
import C30RTod5AnActualExtraHarmonicCartesianRoomReadsTheSameOldSolvedFillingReferenceVolumeWithoutRechoosingTheGraphAtlasR3
import C30RTod5TheWeakTestFluxDensityOfTheActuallySolvedGraphMovesToItsTrueCartesianRoomWithoutChangingThePhysicalNumeratorR3

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
 [IsManifold CutModel ∞ X][T2Space X][MeasurableSpace X][BorelSpace X]
 [Nonempty X][SecondCountableTopology X][CompactSpace X][PreconnectedSpace X]

theorem c30rTod5_the_original_padded_test_on_the_old_graph_can_be_read_in_its_physical_extra_annuli_without_replacing_any_chart
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (D:ActualFillingNativeADMAtlas A)(s:ℝ)(u v:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)(V:ContMDiff CutModel RModel ∞ v)
    (he:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
    (B:ℝ)(Bp:0<B)(localized:∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u)
    (e:Bool→OpenPartialHomeomorph X SpaceModel)(base:X)(R:Bool→SpaceModel→Matrix Ix3 Ix3 ℝ)
    (S:Bool→Set X)(ann:Set SpaceModel)
    (ms:∀ b,MeasurableSet (S b))(sub:∀ b,S b⊆(e b).source)
    (apart:Disjoint (S true) (S false))
    (setRead:∀b,(e b) '' (S b)=ann)
    (cutoff:∀b x,x∈S b→v x=u x)
    (Diffeo:∀b p x,x∈(e b).source∩(A.chart p).source→
      DifferentiableAt ℝ (A.chart p∘(e b).symm) (e b x))
    (Gamma:∀b p x,x∈(e b).source∩(A.chart p).source→
      R b (e b x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p∘(e b).symm) (e b x))
    (w:SpaceModel→ℝ)(G:Cov2)(z:SpaceModel→SpaceTimeModel)
    (heightRead:∀b x,x∈S b→w (e b x)=u x):
    let R₀:=D.registerSameHeight s u
      (fun p=>(contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).of_le (by simp)) P
    let flux (x:X):=∑ i:Ix3,
      chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x)*
        R₀.current.field x (A.chart x x) i
    let pair (y:SpaceModel):=∑i:Ix3,
      fderiv ℝ w y (endUnitAxis i)*
        stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y) i
    (∀b, ContinuousOn (actualHorizontalChartDensity (R b)) ((e b).target)) →
    (∀b x,x∈S b→ actualHorizontalChartDensity (R b) (e b x)*flux x=pair (e b x)) →
    (∀x,x∉S true∪S false→|v x|≤B ∨ 0≤flux x)→
    (∫y in ann,(if B< |w y| then pair y else 0))≤0:=by
  intro R₀ flux pair rc read static
  obtain ⟨F,I,_,test⟩:=
    c30rTod5_the_actual_maximal_graph_on_its_closed_filling_owns_its_padded_end_tests_and_the_same_continuous_flux_in_every_original_chart
      A D s u v U V he P zero B localized
  let Fclip:X→ℝ:=fun x=>if B < |v x| then flux x else 0
  have vm:Measurable v:=V.continuous.measurable
  have cm:Measurable Fclip:=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp vm))
      F.measurable measurable_const
  have copy(b:Bool):(∫x in S b,Fclip x ∂A.volume)=∫y in ann,(if B< |w y| then pair y else 0):=by
    have measure:=c30rTod5_the_actual_old_reference_volume_has_its_genuine_write_in_an_additional_physical_harmonic_annular_chart
      A (e b) base (R b) (Diffeo b) (Gamma b)
    have rMeasure:A.volume.restrict (S b)=
        (nullAreaWrittenChartMeasure (e b) base volume (actualHorizontalChartDensity (R b))).restrict (S b):=by
      have h:=congrArg (fun μ:Measure X=>μ.restrict (S b)) measure
      rwa [Measure.restrict_restrict (ms b),inter_eq_self_of_subset_left (sub b)] at h
    have mi:MeasurableSet ((e b) '' S b):=nullArea_regular_image_borel (e b) (ms b) (sub b)
    have ci:ContinuousOn (actualHorizontalChartDensity (R b)) ((e b) '' S b):=
      (rc b).mono (image_subset_iff.2 (fun x hx=>(e b).map_source (sub b hx)))
    change ∫ x,Fclip x ∂(A.volume.restrict (S b))=_
    rw [rMeasure]
    rw [nullArea_written_chart_setIntegral (e b) base volume (actualHorizontalChartDensity (R b))
      (ms b) (sub b) Fclip cm (ci.aemeasurable mi) (fun _ _=>Real.sqrt_nonneg _)]
    rw [setRead b]
    apply setIntegral_congr_fun ((setRead b) ▸ mi)
    intro y hy
    obtain ⟨x,hx,rfl⟩:=show y∈(e b) '' S b from (setRead b).symm ▸ hy
    dsimp only
    rw [(e b).left_inv (sub b hx)]
    change actualHorizontalChartDensity (R b) (e b x)*(if B< |v x| then flux x else 0)=_
    rw [cutoff b x hx, heightRead b x hx]
    by_cases h:B< |u x|
    · simp only [if_pos h,read b x hx]
    · simp only [if_neg h,mul_zero]
  have eq:(∫x in S true,Fclip x ∂A.volume)=(∫x in S false,Fclip x ∂A.volume):=
    (copy true).trans (copy false).symm
  have I₀:=c30rTod5_the_actual_reflected_outer_annular_flux_of_one_page_is_nonpositive_without_recharting_the_other_physical_points
    A.volume (S true) (S false) (ms true) (ms false) apart v flux vm I B Bp
    (fun n=>test _ (one_div_pos.mpr (by positivity))) eq static
  exact (copy true) ▸ I₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_padded_test_on_the_old_graph_can_be_read_in_its_physical_extra_annuli_without_replacing_any_chart
