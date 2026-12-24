import C30RSeatSpin.OriginalPhysicalTheSameCountedAngularSphereRelabelsItsLiteralInnerLogProductWithoutChangingAnyTrueDepthR2
import TOD2_C30R_ACTUAL_THE_CLOSED_COMPACT_REMAINDER_OF_THE_GENUINE_OPEN_ENDS_PAYS_ALL_NAMED_TAILS_THE_POSITIVE_OLD_ADM_MASS_AND_THE_ONE_ORIGINAL_DYONIC_PHASE_M420

/-! Read a counted actual logarithmic end in the original maximal
slice atlas. Its own closed deep strata and compact angular levels
give the native lapse-cutoff collar. The same chart, not an unrelated
cofinal crossing, also gives the physical spherical end required by
the two-branch recognition, and every sufficiently late old point
automatically lies beyond any true spherical cut. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology Tod4 RestHarmonic SpinClifford SpinEnd
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000

theorem the_original_counted_smooth_log_product_makes_its_own_old_escaping_collar_and_Euclidean_spherical_writer_with_no_extra_label_matching_premise
    {Q Y : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y]
    (A : ActualSpatialMetricAtlas Q)
    (ai : ∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (lo : ℝ)
    (target : e.target=Ioi lo ×ˢ (univ : Set Y))
    (cs : ∀a>lo,IsClosed {q | q∈e.source ∧ a≤(e q).1})
    (depth : ContMDiffOn CutModel RModel ∞ (fun q=>(e q).1) e.source)
    (sphere : Y≃ₜactualTopologicalAngularStandardSphere) :
    ∃ (P : RestMassActualEscapingCollar A) (ang : Y≃ₜActualEndUnitSphere)
      (I : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)),
      P.U=e.source ∧ (∀q,P.σ q=(e q).1) ∧ P.base=lo+2 ∧
      I.source=P.U ∧ I.target=Ioi lo ×ˢ (univ : Set ActualEndUnitSphere) ∧
      (∀q,(I q).1=P.σ q ∧ (I q).2=ang (e q).2) ∧
      (∀s y,I.symm (s,ang y)=e.symm (s,y)) ∧
      (∀a:ℝ,∃q∈P.U,a≤P.σ q) ∧
      (∀d>lo,IsClosed {q|q∈I.source ∧ d≤(I q).1}) ∧
      ∀d:ℝ,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,q∈I.source ∧ d≤(I q).1 := by
  classical
  obtain ⟨ang,I,sourceI,targetI,coordinates,inverse,cut⟩:=
    the_same_counted_inner_angle_has_its_own_physical_sphere_reader_with_no_change_to_any_original_log_depth_event_or_open_or_closed_cut
      e lo target sphere
  have band(a b:ℝ)(ha:lo+2-1≤a)(ab:a≤b):
      IsCompact {q|q∈e.source ∧ (e q).1∈Icc a b} := by
    let D := Icc a b ×ˢ (univ : Set Y)
    have sub : D⊆e.target:=by
      rw [target]
      intro z hz
      have hb : a≤z.1 := hz.1.1
      have hl : lo<z.1 := by linarith only [ha,hb]
      exact ⟨hl,hz.2⟩
    have r : {q|q∈e.source ∧ (e q).1∈Icc a b}=e.symm '' D := by
      ext q
      constructor
      · rintro ⟨src,qn⟩
        exact ⟨e q,⟨qn,mem_univ _⟩,e.left_inv src⟩
      · rintro ⟨z,hz,rfl⟩
        have h:=sub hz
        refine ⟨e.map_target h,?_⟩
        rw [e.right_inv h]
        exact hz.1
    rw [r]
    exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (e.continuousOn_symm.mono sub)
  let P : RestMassActualEscapingCollar A := {
    U := e.source
    openU := e.open_source
    σ := fun q=>(e q).1
    base := lo+2
    localSmooth := by
      intro p y hy hx
      exact contMDiffAt_iff_contDiffAt.mp
        (((depth _ hx).contMDiffAt (e.open_source.mem_nhds hx)).comp _
          ((ai p).contMDiffAt ((A.chart p).open_target.mem_nhds hy)))
    closedTail := fun a ha=>cs a (by linarith only [ha])
    compactBand := band }
  have src : I.source=P.U := sourceI
  have coord (q:Q):(I q).1=P.σ q := (coordinates q).1
  refine ⟨P,ang,I,rfl,fun _=>rfl,rfl,src,targetI,
    fun q=>⟨coord q,(coordinates q).2⟩,inverse,?_,?_,?_⟩
  · intro a
    let z : ℝ×Y := (max a lo+1,Classical.choice (inferInstance : Nonempty Y))
    have k : z∈e.target := by
      rw [target]
      exact ⟨(le_max_right a lo).trans_lt (lt_add_one _),mem_univ _⟩
    refine ⟨e.symm z,e.map_target k,?_⟩
    change a≤(e (e.symm z)).1
    rw [e.right_inv k]
    exact (le_max_left a lo).trans (lt_add_one _).le
  · intro d hd
    rw [(cut d).1]
    exact cs d hd
  · intro d
    obtain ⟨n,hn⟩:=exists_nat_gt (d-P.base)
    refine ⟨n,fun q h=>?_⟩
    have row : q∈P.U ∧ P.base+(n:ℝ)<P.σ q:=h
    refine ⟨src.symm ▸ row.1,?_⟩
    rw [coord]
    linarith only [hn,row.2]

#print axioms the_original_counted_smooth_log_product_makes_its_own_old_escaping_collar_and_Euclidean_spherical_writer_with_no_extra_label_matching_premise
end
end EMClassification.Tod3.Recovery

