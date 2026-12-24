import C30RSeatSpin.OriginalPhysicalTheWholeOriginalAngularSurfaceHasOneContinuousInjectiveFanCoordinateMapGluedByTheSameEdgeValues
import Mathlib.Analysis.Convex.Join

/-! The exact common angular map sends the two halves of each native
wire to the two complete line segments, using its own labelled midpoint.
Each original physical round disk maps onto the convex cone of its own
entire physical rim and its own centre. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Rim" => sphere (0:ℂ) 1
local notation "Disk" => closedBall (0:ℂ) 1

private theorem native_unit_inl {I J : Type*} (i j : I) :
    actualNativeWireCoordinateUnit (Sum.inl i : I⊕J) (Sum.inl j)=actualNativeWireCoordinateUnit i j := by
  by_cases h : j=i
  · subst j
    simp
  · rw [actualNativeWireCoordinateUnit_of_ne (fun e=>h (Sum.inl.inj e)),
      actualNativeWireCoordinateUnit_of_ne h]

private theorem native_unit_inr {I J : Type*} (i j : J) :
    actualNativeWireCoordinateUnit (Sum.inr i : I⊕J) (Sum.inr j)=actualNativeWireCoordinateUnit i j := by
  by_cases h : j=i
  · subst j
    simp
  · rw [actualNativeWireCoordinateUnit_of_ne (fun e=>h (Sum.inr.inj e)),
      actualNativeWireCoordinateUnit_of_ne h]


variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {S : Set X} {G : ActualNativePhysicalAngularSkeletonGraph S}
variable {W : ActualNativeAngularWireCatalogue G} {F : ActualNativeAngularRoundDiskCensus S}
variable {B : ActualNativeAngularSkeletonBarycentricMap W}

namespace ActualNativeAngularGlobalFanMap

variable (A : ActualNativeAngularGlobalFanMap F B)

theorem the_actual_angular_vertex_has_its_exact_label_coordinate (v : ↥G.vertex) :
    A.coordinate (W.vertexPoint v).val=actualNativeWireCoordinateUnit (Sum.inl (Sum.inl v)) := by
  rw [A.exactGraph]
  funext n
  cases n with
  | inl n =>
    change B.coordinate (W.vertexPoint v) n=_
    rw [B.vertex_exact]
    simp only [native_unit_inl]
  | inr k => simp [ActualNativeAngularRoundDiskCensus.graphCode,actualNativeWireCoordinateUnit]

theorem the_actual_edge_coordinate_reads_its_two_endpoints_and_its_own_midpoint_with_no_other_labels
    (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right) :
    let u := W.ratio i t
    A.coordinate (W.point i t).val=fun n=>
      max 0 (1-2*u)*actualNativeWireCoordinateUnit (Sum.inl (W.leftNode i)) n+
        min (2*u) (2-2*u)*actualNativeWireCoordinateUnit (Sum.inl (W.midNode i)) n+
        max 0 (2*u-1)*actualNativeWireCoordinateUnit (Sum.inl (W.rightNode i)) n := by
  rw [A.exactGraph]
  funext n
  cases n with
  | inl n =>
    change B.coordinate (W.point i t) n=_
    rw [B.edge_exact]
    simp only [ActualNativeAngularWireCatalogue.weights,native_unit_inl]
  | inr j =>
    simp [ActualNativeAngularRoundDiskCensus.graphCode,actualNativeWireCoordinateUnit]

private theorem original_edge_ratio_bounds (i : ↥G.edge)
    (t : Icc (W.band i).left (W.band i).right) :
    W.ratio i t∈Icc (0:ℝ) 1 := by
  have dp := sub_pos.mpr (W.band i).width
  exact ⟨div_nonneg (sub_nonneg.mpr t.property.1) dp.le,
    (div_le_one dp).mpr (sub_le_sub_right t.property.2 _)⟩

private theorem original_edge_ratio_is_onto_the_ordinary_unit_interval
    (i : ↥G.edge) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    ∃t : Icc (W.band i).left (W.band i).right,W.ratio i t=u := by
  let l := (W.band i).left
  let d := (W.band i).right-l
  have dp : 0<d := sub_pos.mpr (W.band i).width
  have tL : l≤l+u*d := le_add_of_nonneg_right (mul_nonneg hu.1 dp.le)
  have tR : l+u*d≤(W.band i).right := by
    have ub := mul_le_of_le_one_left dp.le hu.2
    dsimp [d,l] at *
    linarith only [ub]
  let t : Icc (W.band i).left (W.band i).right := ⟨l+u*d,tL,tR⟩
  refine ⟨t,?_⟩
  change (l+u*d-l)/d=u
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ dp.ne']

private theorem weights_first_half (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right)
    (h : W.ratio i t≤1/2) :
    A.coordinate (W.point i t).val=
      (1-2*W.ratio i t) • actualNativeWireCoordinateUnit (Sum.inl (W.leftNode i))+
      (2*W.ratio i t) • actualNativeWireCoordinateUnit (Sum.inl (W.midNode i)) := by
  rw [A.the_actual_edge_coordinate_reads_its_two_endpoints_and_its_own_midpoint_with_no_other_labels]
  have h₁ : 0≤1-2*W.ratio i t := by linarith
  have h₂ : 2*W.ratio i t≤2-2*W.ratio i t := by linarith
  have h₃ : 2*W.ratio i t-1≤0 := by linarith
  funext n
  simp only [max_eq_right h₁,max_eq_left h₃,min_eq_left h₂,zero_mul,add_zero,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]

private theorem weights_second_half (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right)
    (h : 1/2≤W.ratio i t) :
    A.coordinate (W.point i t).val=
      (1-(2*W.ratio i t-1)) • actualNativeWireCoordinateUnit (Sum.inl (W.midNode i))+
      (2*W.ratio i t-1) • actualNativeWireCoordinateUnit (Sum.inl (W.rightNode i)) := by
  rw [A.the_actual_edge_coordinate_reads_its_two_endpoints_and_its_own_midpoint_with_no_other_labels]
  have h₁ : 1-2*W.ratio i t≤0 := by linarith
  have h₂ : 2-2*W.ratio i t≤2*W.ratio i t := by linarith
  have h₃ : 0≤2*W.ratio i t-1 := by linarith
  funext n
  simp only [max_eq_right h₃,max_eq_left h₁,min_eq_right h₂,zero_mul,zero_add,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

theorem the_actual_closed_physical_wire_maps_onto_exactly_both_full_native_half_segments (i : ↥G.edge) :
    range (fun t : Icc (W.band i).left (W.band i).right=>A.coordinate (W.point i t).val) =
      segment ℝ (actualNativeWireCoordinateUnit (Sum.inl (W.leftNode i)))
        (actualNativeWireCoordinateUnit (Sum.inl (W.midNode i))) ∪
      segment ℝ (actualNativeWireCoordinateUnit (Sum.inl (W.midNode i)))
        (actualNativeWireCoordinateUnit (Sum.inl (W.rightNode i))) := by
  rw [segment_eq_image,segment_eq_image]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    have h := original_edge_ratio_bounds i t
    rcases le_total (W.ratio i t) (1/2) with l|r
    · exact Or.inl ⟨2*W.ratio i t,⟨by linarith [h.1],by linarith⟩,(A.weights_first_half i t l).symm⟩
    · exact Or.inr ⟨2*W.ratio i t-1,⟨by linarith,by linarith [h.2]⟩,(A.weights_second_half i t r).symm⟩
  · rintro (left|right)
    · obtain ⟨a,ha,rfl⟩ := left
      have ah : a/2∈Icc (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
      obtain ⟨t,rt⟩ := original_edge_ratio_is_onto_the_ordinary_unit_interval i (a/2) ah
      have half : W.ratio i t≤1/2 := by rw [rt]; linarith [ha.2]
      have twice : 2*W.ratio i t=a := by rw [rt]; ring
      refine ⟨t,?_⟩
      change A.coordinate (W.point i t).val= _
      rw [A.weights_first_half i t half,twice]
    · obtain ⟨a,ha,rfl⟩ := right
      have ah : (1+a)/2∈Icc (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
      obtain ⟨t,rt⟩ := original_edge_ratio_is_onto_the_ordinary_unit_interval i ((1+a)/2) ah
      have half : 1/2≤W.ratio i t := by rw [rt]; linarith [ha.1]
      have twice : 2*W.ratio i t-1=a := by rw [rt]; ring
      refine ⟨t,?_⟩
      change A.coordinate (W.point i t).val= _
      rw [A.weights_second_half i t half,twice]

def nativeRadialDiskPoint (p : Rim) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : Disk :=
  ⟨r • p.val,by
    have n : ‖p.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1,n,mul_one]
    exact hr.2⟩

theorem on_each_actual_ray_the_physical_coordinate_is_the_segment_from_its_own_centre_to_its_own_rim
    (i : ↥F.faces) (p : Rim) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    A.coordinate ((F.nativeDisk i).disk (nativeRadialDiskPoint p r hr)).val=
      (1-r) • actualNativeWireCoordinateUnit (Sum.inr i)+
        r • A.coordinate (F.boundaryPoint i p).val := by
  rw [A.exactDisk,A.exactGraph]
  have n : ‖p.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  have rn : ‖(nativeRadialDiskPoint p r hr).val‖=r := by
    change ‖r • p.val‖=r
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1,n,mul_one]
  funext a
  cases a with
  | inl a =>
    change actualRoundAngularRadialExtension (fun q=>B.coordinate (F.boundaryPoint i q) a) (r • p.val)=_
    rw [actual_round_disk_radial_extension_preserves_every_true_boundary_coordinate_and_its_positive_ray _ p r hr.1]
    simp [actualNativeWireCoordinateUnit,ActualNativeAngularRoundDiskCensus.graphCode,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  | inr j =>
    simp only [ActualNativeAngularRoundDiskCensus.diskCode,ActualNativeAngularRoundDiskCensus.graphCode,rn,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,add_zero,native_unit_inr]

theorem the_same_actual_disk_image_is_the_convex_join_of_its_real_labelled_centre_and_its_entire_physical_rim
    (i : ↥F.faces) :
    range (fun z : Disk=>A.coordinate ((F.nativeDisk i).disk z).val) =
      convexJoin ℝ {actualNativeWireCoordinateUnit (Sum.inr i)}
        (range (fun p : Rim=>A.coordinate (F.boundaryPoint i p).val)) := by
  ext u
  rw [mem_convexJoin]
  constructor
  · rintro ⟨z,rfl⟩
    by_cases hz : z.val=0
    · let p : Rim := ⟨1,by simp [mem_sphere,dist_zero_right]⟩
      have rz : nativeRadialDiskPoint p 0 ⟨le_rfl,zero_le_one⟩=z := Subtype.ext (by change (0:ℝ) • p.val=z.val; rw [zero_smul,hz])
      refine ⟨_,mem_singleton _,_,⟨p,rfl⟩,?_⟩
      rw [segment_eq_image]
      exact ⟨0,⟨le_rfl,zero_le_one⟩,(A.on_each_actual_ray_the_physical_coordinate_is_the_segment_from_its_own_centre_to_its_own_rim
        i p 0 ⟨le_rfl,zero_le_one⟩).symm.trans
          (congrArg (fun z : Disk=>A.coordinate ((F.nativeDisk i).disk z).val) rz)⟩
    · let p := actualRoundAngularRadialDirection z.val hz
      have hr : ‖z.val‖∈Icc (0:ℝ) 1 := ⟨norm_nonneg _,by simpa only [mem_closedBall,dist_zero_right] using z.property⟩
      have rz : nativeRadialDiskPoint p ‖z.val‖ hr=z :=
        Subtype.ext (actual_round_angular_direction_recovers_the_same_original_positive_ray z.val hz)
      refine ⟨_,mem_singleton _,_,⟨p,rfl⟩,?_⟩
      rw [segment_eq_image]
      exact ⟨_,hr,(A.on_each_actual_ray_the_physical_coordinate_is_the_segment_from_its_own_centre_to_its_own_rim
        i p ‖z.val‖ hr).symm.trans
          (congrArg (fun z : Disk=>A.coordinate ((F.nativeDisk i).disk z).val) rz)⟩
  · rintro ⟨c,hc,v,⟨p,rfl⟩,hv⟩
    obtain rfl : c=actualNativeWireCoordinateUnit (Sum.inr i) := mem_singleton_iff.mp hc
    rw [segment_eq_image] at hv
    obtain ⟨r,hr,rfl⟩ := hv
    exact ⟨_,A.on_each_actual_ray_the_physical_coordinate_is_the_segment_from_its_own_centre_to_its_own_rim i p r hr⟩

end ActualNativeAngularGlobalFanMap

#print axioms ActualNativeAngularGlobalFanMap.the_actual_closed_physical_wire_maps_onto_exactly_both_full_native_half_segments
#print axioms ActualNativeAngularGlobalFanMap.on_each_actual_ray_the_physical_coordinate_is_the_segment_from_its_own_centre_to_its_own_rim
#print axioms ActualNativeAngularGlobalFanMap.the_same_actual_disk_image_is_the_convex_join_of_its_real_labelled_centre_and_its_entire_physical_rim
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
