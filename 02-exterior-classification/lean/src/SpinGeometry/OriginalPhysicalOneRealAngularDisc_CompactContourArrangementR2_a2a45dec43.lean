import C30RSeatSpin.OriginalPhysicalEachNewAngularDiscCanCutAllOldNativeContourArcsTransverselyAndMissTheirExistingCrossingsR2
import C30RSeatSpin.OriginalPhysicalEveryActualCompactAngularAtlasHasAFiniteCoverByNestedNativeDiscsWithTheirOwnWholeSmoothCirclesR2

/-! Add one actual angular chart disc to genuinely chosen earlier contours.
Only the same original chart transitions are differentiated. Each parameter
window is the compact part of the earlier circle physically in the new
closed chart disc. Thus the regular-radius argument pays the exact
intersections in the original angular carrier, rather than in an auxiliary
copy of the parameter plane. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {X : Type*} [TopologicalSpace X]

theorem original_actual_angular_chart_changes_are_smooth_in_their_own_native_two_coordinates
    [ChartedSpace OriginalNativeAnglePlane X] [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X]
    (p q : X) :
    let c := chartAt OriginalNativeAnglePlane p
    let d := chartAt OriginalNativeAnglePlane q
    ContDiffOn ℝ ∞ (d ∘ c.symm) (c.target ∩ c.symm ⁻¹' d.source) := by
  let c := chartAt OriginalNativeAnglePlane p
  let d := chartAt OriginalNativeAnglePlane q
  let g := c.symm.trans d
  have h : g ∈ contDiffGroupoid ∞ (𝓘(ℝ,OriginalNativeAnglePlane)) :=
    StructureGroupoid.compatible _ (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid,contDiffPregroupoid] at h
  change ContDiffOn ℝ ∞ (d ∘ c.symm) (c.target∩c.symm ⁻¹' d.source)
  simpa [g,OpenPartialHomeomorph.trans_source,mfld_simps] using h.1

namespace ActualOriginalNativeAngularDiscSeed

theorem each_true_circle_point_remains_in_the_same_closed_outer_disk
    (D : ActualOriginalNativeAngularDiscSeed X) {r : ℝ} (p : 0≤r) (h : r≤D.limit) (t : ℝ) :
    D.realCircle r t∈D.actualClosedDisc D.limit := by
  refine ⟨D.realCircleColumn r t,?_,rfl⟩
  change originalAngularDiscRadiusSq (D.chart D.center) (D.realCircleColumn r t)≤D.limit^2
  rw [D.realCircleColumn_radius]
  exact (sq_le_sq₀ p (p.trans h)).2 h

theorem each_true_circle_point_reads_the_same_squared_radial_coordinate
    (D : ActualOriginalNativeAngularDiscSeed X) {r : ℝ} (p : 0≤r) (h : r≤D.limit) (t : ℝ) :
    originalAngularDiscRadiusSq (D.chart D.center) (D.chart (D.realCircle r t))=r^2 := by
  rw [(D.same_real_circle_stays_in_its_chart_and_reads_its_native_columns p h t).2,D.realCircleColumn_radius]

theorem the_actual_full_closed_outer_disk_stays_in_its_own_native_chart
    (D : ActualOriginalNativeAngularDiscSeed X) :
    D.actualClosedDisc D.limit⊆D.chart.source := by
  rintro _ ⟨y,hy,rfl⟩
  exact D.chart.map_target (D.fits _ hy)

end ActualOriginalNativeAngularDiscSeed

theorem one_actual_new_angular_chart_disc_can_be_chosen_to_meet_all_the_same_old_contours_transversely_and_no_existing_crossing
    [T2Space X] [ChartedSpace OriginalNativeAnglePlane X]
    [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X]
    {I : Type*} [Countable I]
    (N : ActualOriginalNativeAngularDiscSeed X)
    (old : I→ActualOriginalNativeAngularDiscSeed X) (r : I→ℝ)
    (nativeN : N.chart=chartAt OriginalNativeAnglePlane N.center)
    (nativeOld : ∀i,(old i).chart=chartAt OriginalNativeAnglePlane (old i).center)
    (fit : ∀i,0<r i ∧ r i≤(old i).limit)
    (crossings : Set X) (finiteCrossings : crossings.Finite) :
    ∃ s∈Ioo N.inner N.limit,
      Disjoint (N.actualContour s) crossings ∧
      ∀i,((old i).actualContour (r i)∩N.actualContour s).Finite ∧
        ∀u∈Icc (0:ℝ) (2*Real.pi),(old i).realCircle (r i) u∈N.actualContour s→
          deriv (fun w=>originalAngularDiscRadiusSq (N.chart N.center) (N.chart ((old i).realCircle (r i) w))) u≠0 := by
  let rad := originalAngularDiscRadiusSq (N.chart N.center) ∘ N.chart
  let γ (i : I) := (old i).realCircle (r i)
  let K (i : I) := Icc (0:ℝ) (2*Real.pi) ∩ γ i ⁻¹' (N.actualClosedDisc N.limit)
  have Npos : 0<N.limit := N.inner_pos.trans N.inner_lt
  have Kc (i : I) : IsCompact (K i) := by
    have nc := (N.actualClosedDisc_compact Npos.le le_rfl).isClosed
    have gc : Continuous (γ i) := ((old i).true_real_circle_is_continuous_and_its_actual_set_is_compact
      (fit i).1.le (fit i).2).1
    exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (nc.preimage gc)) inter_subset_left
  have df (i : I) (u : ℝ) (hu : u∈K i) : DifferentiableAt ℝ (rad ∘ γ i) u := by
    let O := (old i).chart
    let y := (old i).realCircleColumn (r i) u
    have yin : y∈O.target := (old i).fits _ (by
      rw [(old i).realCircleColumn_radius]
      exact (sq_le_sq₀ (fit i).1.le ((fit i).1.le.trans (fit i).2)).2 (fit i).2)
    have inN : O.symm y∈N.chart.source :=
      N.the_actual_full_closed_outer_disk_stays_in_its_own_native_chart hu.2
    have cd : ContDiffOn ℝ ∞ (N.chart ∘ O.symm) (O.target∩O.symm ⁻¹' N.chart.source) := by
      unfold O
      rw [nativeN,nativeOld i]
      exact original_actual_angular_chart_changes_are_smooth_in_their_own_native_two_coordinates _ _
    have domain : IsOpen (O.target∩O.symm ⁻¹' N.chart.source) :=
      O.continuousOn_symm.isOpen_inter_preimage O.open_target N.chart.open_source
    have D : DifferentiableAt ℝ (N.chart ∘ O.symm) y :=
      (cd.contDiffAt (domain.mem_nhds ⟨yin,inN⟩)).differentiableAt (by simp)
    have P : DifferentiableAt ℝ ((old i).realCircleColumn (r i)) u := by
      unfold ActualOriginalNativeAngularDiscSeed.realCircleColumn
      fun_prop
    have R : DifferentiableAt ℝ (originalAngularDiscRadiusSq (N.chart N.center)) (N.chart (O.symm y)) := by
      unfold originalAngularDiscRadiusSq
      fun_prop
    let F : ℝ→OriginalNativeAnglePlane := (N.chart ∘ O.symm) ∘ (old i).realCircleColumn (r i)
    have hf : DifferentiableAt ℝ F u := D.comp u P
    have result : DifferentiableAt ℝ (originalAngularDiscRadiusSq (N.chart N.center) ∘ F) u := R.comp u hf
    exact result
  obtain ⟨v,hv,miss,reg⟩ :=
    the_same_actual_angular_disc_admits_a_radius_transverse_to_every_registered_old_contour_arc_with_only_finitely_many_hits_and_no_old_double_points
      rad γ K Kc (fun i u hu=>(df i u hu).continuousAt.continuousWithinAt) df crossings finiteCrossings.countable
      (N.inner^2) (N.limit^2) ((sq_lt_sq₀ N.inner_pos.le Npos.le).2 N.inner_lt)
  let s := Real.sqrt v
  have vp : 0<v := (sq_nonneg N.inner).trans_lt hv.1
  have sr : s^2=v := Real.sq_sqrt vp.le
  have sl : N.inner<s :=
    (sq_lt_sq₀ N.inner_pos.le (Real.sqrt_nonneg v)).1 (by rw [sr]; exact hv.1)
  have sh : s<N.limit :=
    (sq_lt_sq₀ (Real.sqrt_nonneg v) Npos.le).1 (by rw [sr]; exact hv.2)
  have sp : 0≤s := (N.inner_pos.trans sl).le
  have read (q : X) (hq : q∈N.actualContour s) : rad q=v ∧ q∈N.actualClosedDisc N.limit := by
    obtain ⟨w,_,rfl⟩ := hq
    refine ⟨(N.each_true_circle_point_reads_the_same_squared_radial_coordinate sp sh.le w).trans sr,?_⟩
    exact N.each_true_circle_point_remains_in_the_same_closed_outer_disk sp sh.le w
  refine ⟨s,⟨sl,sh⟩,Set.disjoint_left.mpr (fun q h hC=>miss q hC (read q h).1),?_⟩
  intro i
  refine ⟨(reg i).2.2.subset ?_,?_⟩
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := hq.1
    have h := read (γ i u) hq.2
    exact ⟨u,⟨⟨hu,h.2⟩,h.1⟩,rfl⟩
  · intro u hu hx
    have h := read (γ i u) hx
    exact (reg i).1 u ⟨hu,h.2⟩ h.1

#print axioms original_actual_angular_chart_changes_are_smooth_in_their_own_native_two_coordinates
#print axioms one_actual_new_angular_chart_disc_can_be_chosen_to_meet_all_the_same_old_contours_transversely_and_no_existing_crossing
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
