import C30RSeatSpin.OriginalPhysicalTheSameNativeClockAndLiteralMaterialSphereProductsPayTheForwardRawCoresWithoutAnyOldEnergy
import C30RSeatSpin.OriginalPhysicalTheSameMarkedRawSphericalTailConsumesAnyActualNormalizedPhysicalLapseTraceWithoutEquatingDepths

/-! A raw spherical product is already assigned to one actual normalized
physical collar. Every sufficiently deep connected raw tail avoids the
compact normalized band at any fixed level. The same actual graph has a
point beyond that level in this raw tail, by the opposite cofinal relation.
The depth of the entire raw tail is therefore on the same side of the band;
both true lapse traces transfer without an independent matching estimate. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric Tod4 RestHarmonic SpinClifford C30RSeatEnds
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_actual_marked_raw_spherical_product_is_later_than_every_normalized_depth_by_its_own_connected_escape_and_the_original_compact_band
    (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet)
    (D:PhysicalReferenceForOneOriginalMark R i)
    (C:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (A:ActualSpatialMetricAtlas Q)
    (W:ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i D C A) :
    ∀t:ℝ,∃s:ℝ,∀q∈W.I.source,s<(W.I q).1→
      q∈(C.room (some i):Set Q) ∧ t<C.depth (some i) q := by
  have dim : 1<Module.rank ℝ SpaceModel := by
    rw [←Module.finrank_eq_rank,show Module.finrank ℝ SpaceModel=3 by simp [SpaceModel]]
    norm_num
  letI : PreconnectedSpace ActualEndUnitSphere :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim (0:SpaceModel) 1)
  intro t
  let d:=C.depth (some i)
  let T:=max (C.start (some i)) t
  let K: Set Q:=(C.room (some i):Set Q)∩d ⁻¹' Icc (C.start (some i)) T
  have kc:IsCompact K:=C.compactSlab (some i) T (le_max_left _ _)
  obtain ⟨con,miss⟩:=
    kn_actual_the_true_original_open_product_its_single_closed_deep_tail_and_connected_angles_produce_all_later_connected_escapes
      W.I W.lo W.start W.late W.target W.closed
  obtain ⟨s,hs,avoid⟩:=miss K kc
  let L:=actualCommonLabelProductTail W.I.symm s
  have enters (z:Q) (hz:z∈W.I.source) : z∈(C.room (some i):Set Q) := by
    have h:=W.same hz
    rw [W.room] at h
    exact h.1
  have reach (z:Q) (hz:z∈L):z∈(C.room (some i):Set Q) := by
    obtain ⟨⟨u,y⟩,lz,rfl⟩:=hz
    have ht:(u,y)∈W.I.target:=by
      rw [W.target]
      exact ⟨(W.late.trans_le hs).trans lz.1,lz.2⟩
    exact enters _ (W.I.map_target ht)
  have seen (z:Q) (hz:z∈W.I.source) (deep:s<(W.I z).1) : z∈L :=
    ⟨W.I z,⟨deep,mem_univ _⟩,W.I.left_inv hz⟩
  obtain ⟨n,cofinal⟩:=W.cofinal (s+1)
  obtain ⟨z,zs,zd⟩:=W.deep (max T (W.P.base+(n:ℝ))+1)
  have zP:z∈knActualTrueOpenPhysicalInnerTail W.P n :=
    ⟨zs,((le_max_right _ _).trans_lt (lt_add_one _)).trans_le zd⟩
  obtain ⟨zi,deep⟩:=cofinal z zP
  have zL:z∈L:=seen z zi ((lt_add_one s).trans_le ((le_max_right _ _).trans deep))
  have zHigh:T<d z:=by
    change T<C.depth (some i) z
    rw [←W.depth]
    exact ((le_max_left _ _).trans_lt (lt_add_one _)).trans_le zd
  have image:IsPreconnected (d '' L):=
    (con s hs).image d ((C.continuousDepth (some i)).mono (fun {q} hq=>reach q hq))
  refine ⟨s,fun q hq hdepth=>⟨enters q hq,?_⟩⟩
  have qL:q∈L:=seen q hq hdepth
  have hi:T<d q:=by
    by_contra! le
    have Ti:T∈d '' L :=
      image.ordConnected.out (show d q∈d '' L from mem_image_of_mem _ qL)
        (show d z∈d '' L from mem_image_of_mem _ zL) ⟨le,zHigh.le⟩
    obtain ⟨x,xL,ex⟩:=Ti
    have xK:x∈K:=by
      refine ⟨reach x xL,?_⟩
      change C.start (some i)≤d x ∧ d x≤T
      rw [ex]
      exact ⟨le_max_left _ _,le_rfl⟩
    exact (Set.disjoint_left.mp avoid) xL xK
  exact (le_max_right _ _).trans_lt hi

theorem the_same_two_lapses_on_each_normalized_physical_collars_deep_tail_vanish_on_its_own_literal_raw_spherical_product
    (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet)
    (D:PhysicalReferenceForOneOriginalMark R i)
    (C:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (A:ActualSpatialMetricAtlas Q)
    (W:ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i D C A)
    (Nₒ N:Q→ℝ)
    (old:∀ε:ℝ,0<ε→∃t:ℝ,∀q∈(C.room (some i):Set Q),t<C.depth (some i) q→Nₒ q<ε)
    (final:∀ε:ℝ,0<ε→∃t:ℝ,∀q∈(C.room (some i):Set Q),t<C.depth (some i) q→N q<ε) :
    ∀ε:ℝ,0<ε→∃s:ℝ,∀q∈W.I.source,s<(W.I q).1→Nₒ q<ε ∧ N q<ε := by
  intro ε ep
  obtain ⟨x,xh⟩:=old ε ep
  obtain ⟨y,yh⟩:=final ε ep
  obtain ⟨s,rel⟩:=
    the_same_actual_marked_raw_spherical_product_is_later_than_every_normalized_depth_by_its_own_connected_escape_and_the_original_compact_band
      R i D C A W (max x y)
  refine ⟨s,?_⟩
  intro q qI qs
  obtain ⟨r,d⟩:=rel q qI qs
  exact ⟨xh q r ((le_max_left _ _).trans_lt d),yh q r ((le_max_right _ _).trans_lt d)⟩

#print axioms the_same_actual_marked_raw_spherical_product_is_later_than_every_normalized_depth_by_its_own_connected_escape_and_the_original_compact_band
#print axioms the_same_two_lapses_on_each_normalized_physical_collars_deep_tail_vanish_on_its_own_literal_raw_spherical_product
end
end EMClassification.Tod3.Recovery
