import C30RSeatEndsPhysicalResults
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4 Tod3.SpinClifford Tod3.RestHarmonic MeasureTheory
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- A unit test in the *original* orbit quotient at an arbitrary chosen deep orbit.
All supports, the source measure and the compact lifted set belong to the very same
section that carries the cooriented degree. In particular the signed pullback need
not be pointwise positive. The open target can be made disjoint from any specified
compact core, independently of the number of reference sheets. -/
theorem the_same_R20_physical_section_owns_a_genuine_unit_target_test_and_compact_source_shelf_in_every_chosen_neighborhood_of_each_actual_orbit
    {H : ClassificationInput (M:=M) (S:=S)} (R : OriginalC30RSignedDegreeSection H) :
    let G := R.sectionSet
    let Q := OrbitSpace H.flow H.outside
    let π := fun x:G => H.actualOrbitProjection x.val
    letI : Nonempty G := ⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∃ B:ActualSpatialMetricAtlas G,
      (∀p j x, x∈(B.chart p).source∩(B.chart j).source →
        0 < (actualSpatialJacobian (B.transition p j) (B.chart p x)).det) ∧
      ∀ (q:Q) (V:Set Q), IsOpen V → q∈V →
        ∃(e:OpenPartialHomeomorph Q SpaceModel)(f:SpaceModel→ℝ)(K:Set SpaceModel),
          q∈e.source ∧ ContDiff ℝ ∞ f ∧ IsCompact K ∧ K⊆e.target ∧
          (∀z∉K,f z=0) ∧ (∀z,0≤f z) ∧ 0 < f (e q) ∧ (∫z,f z)=1 ∧
          let L := e.symm '' K
          let F := actualOriginalProjectionLocalSignedScalar B π e f
          q∈L ∧ IsCompact L ∧ L⊆V ∧ IsCompact (π ⁻¹' L) ∧
          (∀x, π x ∉ L → F x = 0) ∧ Integrable F B.volume ∧ (∫x,F x ∂B.volume)=1 := by
  classical
  intro G Q π
  let _ : Nonempty G := ⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  obtain ⟨_,B,_,E,_,_,_,_,sg,_,cover,_,degree⟩ :=
    R.the_same_original_physical_section_has_local_signed_degree_one_against_all_compact_top_tests_in_every_true_positively_oriented_orbit_room_with_identical_source_and_target_spacetime_orientations_and_all_smooth_raw_projection_readers
  refine ⟨B,sg,?_⟩
  intro q V vo vq
  obtain ⟨e,ee,here⟩ := cover q
  obtain ⟨O,oo,oq,ot,paid⟩ := degree q e ee here
  let U := O ∩ (e.target ∩ e.symm ⁻¹' V)
  have uo : IsOpen U := oo.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target vo)
  have uq : e q∈U := ⟨oq,e.map_source here, show e.symm (e q)∈V by rw [e.left_inv here]; exact vq⟩
  obtain ⟨f,K,fs,kc,ku,off,nn,pos,one⟩ :=
    originalEnd_a_normalized_compact_top_test_with_unit_integral_exists_in_every_actual_open_spatial_room U uo (e q) uq
  have kt : K⊆e.target := fun z hz => (ku hz).2.1
  have inK : e q∈K := by
    by_contra hn
    exact pos.ne' (off _ hn)
  have mass := (paid f K fs kc (fun z h => (ku h).1) off).trans one
  refine ⟨e,f,K,here,fs,kc,kt,off,nn,pos,one,?_⟩
  intro L F
  have comp : IsCompact L := kc.image_of_continuousOn (e.symm.continuousOn.mono kt)
  have sub : L⊆V := by
    rintro y ⟨z,hz,rfl⟩
    exact (ku hz).2.2
  refine ⟨⟨e q,inK,e.left_inv here⟩,comp,sub,R.proper.isCompact_preimage comp,?_,?_,mass⟩
  · intro x hx
    let O₀ := π ⁻¹' e.source
    by_cases h : x∈O₀
    · have miss : e (π x)∉K := fun t => hx ⟨e (π x),t,e.left_inv h⟩
      have same : actualOriginalProjectionWriting B (e∘π) x (B.chart x x)=e (π x) := by
        change e (π ((B.chart x).symm (B.chart x x))) = _
        rw [(B.chart x).left_inv (B.memSource x)]
      change O₀.indicator (actualOriginalProjectionGlobalSignedScalar B (e∘π) f) x = 0
      rw [indicator_of_mem h]
      unfold actualOriginalProjectionGlobalSignedScalar actualOriginalSignedPiolaScalar
      rw [same,off _ miss,mul_zero,zero_div]
    · exact indicator_of_notMem h _
  · by_contra no
    have zero : (∫x,F x ∂B.volume)=0 := integral_undef no
    exact one_ne_zero (mass.symm.trans zero)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_R20_physical_section_owns_a_genuine_unit_target_test_and_compact_source_shelf_in_every_chosen_neighborhood_of_each_actual_orbit
