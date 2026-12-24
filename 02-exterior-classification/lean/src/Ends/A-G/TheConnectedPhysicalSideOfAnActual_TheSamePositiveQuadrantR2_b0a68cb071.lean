import C30RSeatEndsConnectedWindows
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

private theorem local_positive_scalar_on_an_original_connected_side
    {M:Type*}[TopologicalSpace M](E:Set M)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels E))(f:M→ℝ)
    (ca:∀ᶠ p in 𝓝 l.point,ContinuousAt f p)
    (no:∀ᶠ p in 𝓝 l.point,p∈E→f p≠0)(seen:∃ᶠ p in l.germ,0<f p):
    {p|0<f p}∈l.germ:=by
  classical
  obtain ⟨B,real,_,write⟩:=l.actual
  obtain ⟨A,branch⟩:=real
  have pick:∀ O∈𝓝 l.point,∃V∈𝓝 l.point,V⊆O ∧ IsPreconnected (B∩V):=by
    rcases branch with eq|eq
    · rw [eq];exact A.pos_cofinal
    · rw [eq];exact A.neg_cofinal
  have exterior:B⊆E:=by
    rcases branch with eq|eq
    · rw [eq];exact A.pos_in
    · rw [eq];exact A.neg_in
  let O:Set M:={p|ContinuousAt f p ∧ (p∈E→f p≠0)}
  have good:O∈𝓝 l.point:=ca.and no
  obtain ⟨V,Vn,small,conn⟩:=pick O good
  have ins:B∩V∈l.germ:=by rw [write];exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds Vn)
  obtain ⟨x,xp,xin⟩:=(seen.and_eventually (show ∀ᶠ y in l.germ,y∈B∩V from ins)).exists
  have fc:ContinuousOn f (B∩V):=fun y yy=>(small yy.2).1.continuousWithinAt
  apply mem_of_superset ins
  intro z zz
  by_contra absent
  have neg:f z≤0:=le_of_not_gt (show ¬0<f z from absent)
  obtain ⟨t,tt,zero⟩:=conn.intermediate_value zz xin fc (show (0:ℝ)∈Icc (f z) (f x) from ⟨neg,xp.le⟩)
  exact ((small tt.2).2 (exterior tt.1)) zero

/-- A relative physical neighbourhood of one old side label controls all
convergent INTERIOR labels, even if another sheet has the identical
ambient limiting point. Nothing is claimed about the second label. -/
theorem all_nearby_original_interior_labels_observe_any_prescribed_relative_neighborhood_of_the_given_true_side
    {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(D:Set M)(hd:D∈l.germ):
    ∀ᶠ k:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) in 𝓝 l,k.point∈H.outside→k.point∈D:=by
  obtain ⟨B,real,_,ls⟩:=l.actual
  have openB:IsOpen B:=by
    obtain ⟨A,eq|eq⟩:=real
    · rw [eq];exact A.pos_open
    · rw [eq];exact A.neg_open
  have lb:B∈l.germ:=by rw [ls];exact self_mem_nhdsWithin
  rw [ls] at hd
  obtain ⟨N,Nn,fit⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
  have P:=OriginalExteriorSideGerm.point_continuous (sheets:=originalExteriorSideLabels H.outside)
  have near:∀ᶠ k in 𝓝 l,k.point∈N:=(P.tendsto l).eventually Nn
  have chooseSide:∀ᶠ k in 𝓝 l,B∈k.germ:=(OriginalExteriorSideGerm.isOpen_germ (sheets:=originalExteriorSideLabels H.outside) B openB).mem_nhds lb
  filter_upwards [near,chooseSide] with k kk side
  intro interior
  rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside k interior] at side
  exact fit ⟨kk,mem_of_mem_nhds side⟩

/-- At a chosen material chart, genuine DOC events cannot cross either
closed null axis. A single observed positive sector, in the filter of
*this* separated side, fixes both signs throughout its entire physical
germ, including all labels of nearby DOC events. No extension of either
old horizon writer into its artificial negative region is used. -/
theorem the_two_original_continuous_inverse_coordinates_are_both_positive_on_the_entire_chosen_exterior_germ_if_the_real_axes_miss_the_DOC_and_one_positive_ray_enters_that_label
    {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(u v:M→ℝ)
    (cu:∀ᶠ p in 𝓝 l.point,ContinuousAt u p)(cv:∀ᶠ p in 𝓝 l.point,ContinuousAt v p)
    (exclude:∀ᶠ p in 𝓝 l.point,p∈H.outside→u p*v p≠0)
    (enters:∃ᶠ p in l.germ,0<u p ∧ 0<v p):
    ∀ᶠ k:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) in 𝓝 l,k.point∈H.outside→0<u k.point∧0<v k.point:=by
  have positive:=local_positive_scalar_on_an_original_connected_side H.outside l (fun p=>min (u p) (v p))
    ((cu.and cv).mono (fun _ h=>h.1.min h.2)) (exclude.mono (fun p h hp eq=>by
      rcases le_total (u p) (v p) with le|le
      · rw [min_eq_left le] at eq;exact h hp (mul_eq_zero.mpr (Or.inl eq))
      · rw [min_eq_right le] at eq;exact h hp (mul_eq_zero.mpr (Or.inr eq)))) (enters.mono (fun _ h=>lt_min h.1 h.2))
  have all:=all_nearby_original_interior_labels_observe_any_prescribed_relative_neighborhood_of_the_given_true_side (H:=H) l _ positive
  exact all.mono (fun _ hk ip=>lt_min_iff.mp (hk ip))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_original_continuous_inverse_coordinates_are_both_positive_on_the_entire_chosen_exterior_germ_if_the_real_axes_miss_the_DOC_and_one_positive_ray_enters_that_label
