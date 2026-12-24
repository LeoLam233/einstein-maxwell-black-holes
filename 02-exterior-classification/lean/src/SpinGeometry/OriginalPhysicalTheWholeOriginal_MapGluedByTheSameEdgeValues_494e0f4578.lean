import C30RSeatSpin.OriginalPhysicalTheSameNativeAngularSkeletonHasItsCoherentFiniteBarycentricCoordinatesWithOneMidpointPerPhysicalEdgeR3
import C30RSeatSpin.OriginalPhysicalTheExactRimWeightsExtendRadiallyAcrossTheirOwnOriginalRoundDiskAndAgreeOnTheWholeBoundaryR2

/-! The angular fan uses the actual finite graph and the actual closed
disks attached to it. It has one vertex label for each original vertex,
each distinct physical-edge midpoint, and each physical-face centre.
The identical graph values are used in every radial cone. This map is
continuous and injective on the entire original carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Rim" => sphere (0:ℂ) 1
local notation "Disk" => closedBall (0:ℂ) 1

structure ActualNativeAngularRoundDiskCensus {X : Type*} [TopologicalSpace X] (S : Set X) where
  faces : Set (Set X)
  finiteFaces : faces.Finite
  closedGraph : IsClosed S
  complement_exact : Sᶜ=⋃U∈faces,U
  differentFaces : faces.PairwiseDisjoint id
  face_open : ∀ i : ↥faces,IsOpen i.val
  nativeDisk : ∀ i : ↥faces,ActualOriginalRoundAngularCell i.val
  frontier_on_graph : ∀ i : ↥faces,frontier i.val⊆S

variable {X : Type*} [TopologicalSpace X] {S : Set X}

def ActualOriginalAngularRegularPolygonCensus.actual_round_disk_census
    {C : Set X} [T2Space X] (Q : ActualOriginalAngularRegularPolygonCensus C) :
    ActualNativeAngularRoundDiskCensus (C∪⋃O∈Q.original.cuts,closure O) where
  faces := Q.original.polygons
  finiteFaces := Q.original.finitePolygons
  closedGraph := Q.original.compactSkeleton.isClosed
  complement_exact := Q.original.skeleton_exact
  differentFaces := Q.original.differentPolygons
  face_open := fun i=>(Q.original.polygonPrice i.val i.property).1
  nativeDisk := fun i=>Classical.choice
    ((Classical.choice (Q.regularCell i.val i.property)).the_same_original_cell_has_its_own_round_disk_with_its_exact_physical_frontier)
  frontier_on_graph := fun i=>by
    rw [(Q.original.every_actual_polygon_is_one_full_complement_component_and_its_entire_frontier_lies_on_the_native_graph i.val i.property).2]
    exact inter_subset_right

namespace ActualNativeAngularRoundDiskCensus

variable (F : ActualNativeAngularRoundDiskCensus S)

def boundaryPoint (i : ↥F.faces) (p : Rim) : S :=
  let z : Disk := ⟨p.val,sphere_subset_closedBall p.property⟩
  ⟨((F.nativeDisk i).disk z).val,F.frontier_on_graph i ((F.nativeDisk i).exactFrontier z |>.1 p.property)⟩

theorem native_boundaryPoint_continuous (i : ↥F.faces) : Continuous (F.boundaryPoint i) :=
  (continuous_subtype_val.comp ((F.nativeDisk i).disk.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem native_boundaryPoint_injective (i : ↥F.faces) : Injective (F.boundaryPoint i) := by
  intro p q eq
  have image : ((F.nativeDisk i).disk ⟨p.val,sphere_subset_closedBall p.property⟩).val=
      ((F.nativeDisk i).disk ⟨q.val,sphere_subset_closedBall q.property⟩).val :=
    congrArg (fun z : S=>z.val) eq
  have diskEq := (F.nativeDisk i).disk.injective (Subtype.ext image)
  exact Subtype.ext (congrArg (fun z : Disk=>z.val) diskEq)

theorem native_face_is_off_graph (i : ↥F.faces) : i.val⊆Sᶜ :=
  fun x h=>(Set.ext_iff.mp F.complement_exact x).2 (mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨i.property,h⟩⟩)

theorem the_same_round_disk_interior_is_off_the_graph_and_all_its_closure_points_on_the_graph_are_on_its_round_boundary
    (i : ↥F.faces) (z : Disk) :
    ((F.nativeDisk i).disk z).val∈S↔z.val∈Rim := by
  constructor
  · intro onGraph
    apply ((F.nativeDisk i).exactFrontier z).2
    refine ⟨((F.nativeDisk i).disk z).property,?_⟩
    rw [(F.face_open i).interior_eq]
    exact fun h=>(F.native_face_is_off_graph i h) onGraph
  · exact fun h=>F.frontier_on_graph i (((F.nativeDisk i).exactFrontier z).1 h)

variable [T2Space X] {G : ActualNativePhysicalAngularSkeletonGraph S}
variable {W : ActualNativeAngularWireCatalogue G} (B : ActualNativeAngularSkeletonBarycentricMap W)

abbrev Label := ActualNativeAngularWireNode G ⊕ ↥F.faces

def graphCode (q : S) : F.Label (G:=G)→ℝ
  | Sum.inl n=>B.coordinate q n
  | Sum.inr _=>0

def diskCode (i : ↥F.faces) (z : Disk) : F.Label (G:=G)→ℝ
  | Sum.inl n=>actualRoundAngularRadialExtension (fun p=>B.coordinate (F.boundaryPoint i p) n) z.val
  | Sum.inr j=>(1-‖z.val‖)*actualNativeWireCoordinateUnit i j

theorem graph_code_continuous : Continuous (F.graphCode B) := by
  refine continuous_pi (fun n=>?_ )
  cases n with
  | inl n => exact (continuous_apply n).comp B.coordinate_continuous
  | inr i => exact continuous_const

theorem disk_code_continuous (i : ↥F.faces) : Continuous (F.diskCode B i) := by
  refine continuous_pi (fun n=>?_ )
  cases n with
  | inl n =>
    exact (the_actual_radial_extension_of_every_continuous_real_rim_weight_is_continuous_even_at_the_original_disc_centre _
      ((continuous_apply n).comp (B.coordinate_continuous.comp (F.native_boundaryPoint_continuous i)))).comp
        continuous_subtype_val
  | inr j =>
    exact (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).mul continuous_const

theorem the_same_boundary_point_has_literally_its_single_graph_barycentric_read_on_every_incident_disk
    (i : ↥F.faces) (z : Disk) (sz : ((F.nativeDisk i).disk z).val∈S) :
    F.diskCode B i z=F.graphCode B ⟨((F.nativeDisk i).disk z).val,sz⟩ := by
  let p : Rim := ⟨z.val,(F.the_same_round_disk_interior_is_off_the_graph_and_all_its_closure_points_on_the_graph_are_on_its_round_boundary i z).1 sz⟩
  have normOne : ‖z.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  funext n
  cases n with
  | inl n =>
    have exactVal := actual_round_disk_radial_extension_preserves_every_true_boundary_coordinate_and_its_positive_ray
      (fun q=>B.coordinate (F.boundaryPoint i q) n) p 1 zero_le_one
    have q : F.boundaryPoint i p=⟨((F.nativeDisk i).disk z).val,sz⟩ := rfl
    simpa only [diskCode,graphCode,p,one_smul,one_mul,q] using exactVal
  | inr j => simp [diskCode,graphCode,normOne]

theorem every_actual_angular_point_uses_one_unambiguous_weight_agreeing_with_its_graph_and_all_of_its_disk_presentations
    (x : X) :
    ∃ a : F.Label (G:=G)→ℝ,
      (∀ q : S,q.val=x→a=F.graphCode B q) ∧
      (∀ i : ↥F.faces,∀ z : Disk,((F.nativeDisk i).disk z).val=x→a=F.diskCode B i z) := by
  by_cases hs : x∈S
  · refine ⟨F.graphCode B ⟨x,hs⟩,?_ ,?_⟩
    · intro q eq
      rw [show q=(⟨x,hs⟩ : S) from Subtype.ext eq]
    · intro i z hz
      have sz : ((F.nativeDisk i).disk z).val∈S := hz.symm ▸ hs
      rw [F.the_same_boundary_point_has_literally_its_single_graph_barycentric_read_on_every_incident_disk B i z sz]
      exact congrArg (F.graphCode B) (Subtype.ext hz.symm)
  · have inside := (Set.ext_iff.mp F.complement_exact x).1 (show x∈Sᶜ from hs)
    obtain ⟨U,hU⟩ := mem_iUnion.mp inside
    obtain ⟨u,hxu⟩ := mem_iUnion.mp hU
    let i : ↥F.faces := ⟨U,u⟩
    let y : closure i.val := ⟨x,subset_closure hxu⟩
    let z := (F.nativeDisk i).disk.symm y
    have rwz : (F.nativeDisk i).disk z=y := (F.nativeDisk i).disk.apply_symm_apply y
    refine ⟨F.diskCode B i z,?_ ,?_⟩
    · intro q hz
      exact (hs (hz ▸ q.property)).elim
    · intro j t ht
      have xj : x∈j.val := by
        by_contra no
        have k : x∈frontier j.val := ⟨ht ▸ ((F.nativeDisk j).disk t).property,
          fun h=>no (interior_subset h)⟩
        exact hs (F.frontier_on_graph j k)
      have eqij : i=j := by
        apply Subtype.ext
        by_contra n
        exact Set.disjoint_left.mp (F.differentFaces i.property j.property n) hxu xj
      subst j
      have tz : t=z := (F.nativeDisk i).disk.injective (Subtype.ext (ht.trans (congrArg (fun p : closure i.val=>p.val) rwz).symm))
      rw [tz]

end ActualNativeAngularRoundDiskCensus

structure ActualNativeAngularGlobalFanMap {G : ActualNativePhysicalAngularSkeletonGraph S} [T2Space X]
    {W : ActualNativeAngularWireCatalogue G} (F : ActualNativeAngularRoundDiskCensus S)
    (B : ActualNativeAngularSkeletonBarycentricMap W) where
  coordinate : X→F.Label (G:=G)→ℝ
  exactGraph : ∀ q : S,coordinate q.val=F.graphCode B q
  exactDisk : ∀ (i : ↥F.faces) (z : Disk),coordinate ((F.nativeDisk i).disk z).val=F.diskCode B i z
  coordinate_continuous : Continuous coordinate
  coordinate_injective : Injective coordinate

namespace ActualNativeAngularRoundDiskCensus
variable [T2Space X] {G : ActualNativePhysicalAngularSkeletonGraph S}
variable {W : ActualNativeAngularWireCatalogue G}

theorem the_actual_original_angular_carrier_has_its_one_continuous_injective_whole_fan_map
    (F : ActualNativeAngularRoundDiskCensus S) (B : ActualNativeAngularSkeletonBarycentricMap W) :
    Nonempty (ActualNativeAngularGlobalFanMap F B) := by
  classical
  choose coordinate fromGraph fromDisk using
    F.every_actual_angular_point_uses_one_unambiguous_weight_agreeing_with_its_graph_and_all_of_its_disk_presentations B
  have exactG (q : S) := fromGraph q.val q rfl
  have exactD (i : ↥F.faces) (z : Disk) := fromDisk ((F.nativeDisk i).disk z).val i z rfl
  have face_at (x : X) (off : x∉S) :
      ∃ (i : ↥F.faces) (z : Disk),((F.nativeDisk i).disk z).val=x ∧ ‖z.val‖<1 := by
    obtain ⟨U,hU⟩ := mem_iUnion.mp ((Set.ext_iff.mp F.complement_exact x).1 (show x∈Sᶜ from off))
    obtain ⟨u,hxu⟩ := mem_iUnion.mp hU
    let i : ↥F.faces := ⟨U,u⟩
    let y : closure i.val := ⟨x,subset_closure hxu⟩
    let z := (F.nativeDisk i).disk.symm y
    have write : ((F.nativeDisk i).disk z).val=x :=
      congrArg (fun q : closure i.val=>q.val) ((F.nativeDisk i).disk.apply_symm_apply y)
    have op : z.val∈ball (0:ℂ) 1 := ((F.nativeDisk i).exactInterior z).2 (write.symm ▸ hxu)
    rw [mem_ball,dist_zero_right] at op
    exact ⟨i,z,write,op⟩
  have c : Continuous coordinate := by
    let I := Option (↥F.faces)
    let pieces : I→Set X
      | none=>S
      | some i=>closure i.val
    letI : Fintype ↥F.faces := F.finiteFaces.fintype
    letI : Finite I := inferInstance
    have closed (i : I) : IsClosed (pieces i) := by
      cases i
      · exact F.closedGraph
      · exact isClosed_closure
    have cov : (⋃ i:I,pieces i)=univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      by_cases onS : x∈S
      · exact mem_iUnion.mpr ⟨none,onS⟩
      · obtain ⟨i,z,eq,_⟩ := face_at x onS
        exact mem_iUnion.mpr ⟨some i,eq ▸ ((F.nativeDisk i).disk z).property⟩
    have con (i : I) : ContinuousOn coordinate (pieces i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      cases i with
      | none =>
        change Continuous (fun x : S=>coordinate x.val)
        have eq : (fun x : S=>coordinate x.val)=F.graphCode B := funext exactG
        rw [eq]
        exact F.graph_code_continuous B
      | some i =>
        change Continuous (fun x : closure i.val=>coordinate x.val)
        have eq (x : closure i.val) : coordinate x.val=F.diskCode B i ((F.nativeDisk i).disk.symm x) :=
          fromDisk x.val i _ (congrArg (fun q : closure i.val=>q.val) ((F.nativeDisk i).disk.apply_symm_apply x))
        have same : (fun x : closure i.val=>coordinate x.val)=
            (F.diskCode B i) ∘ (F.nativeDisk i).disk.symm := funext eq
        rw [same]
        exact (F.disk_code_continuous B i).comp (F.nativeDisk i).disk.symm.continuous
    have loc : LocallyFinite pieces := fun _=>⟨univ,univ_mem,Set.toFinite _⟩
    have out := loc.continuousOn_iUnion closed con
    rw [cov] at out
    exact continuousOn_univ.mp out
  have diff {x y : X} (hx : x∈S) (hy : y∉S) :
      coordinate x≠coordinate y := by
    obtain ⟨i,t,yt,r⟩ := face_at y hy
    intro eq
    have compare := congrFun ((fromGraph x ⟨x,hx⟩ rfl).symm.trans (eq.trans (fromDisk y i t yt))) (Sum.inr i)
    change (0:ℝ)=(1-‖t.val‖)*actualNativeWireCoordinateUnit i i at compare
    rw [actualNativeWireCoordinateUnit_self,mul_one] at compare
    linarith only [compare,r]
  have inj : Injective coordinate := by
    intro x y eq
    by_cases xs : x∈S
    · by_cases ys : y∈S
      · have both := (fromGraph x ⟨x,xs⟩ rfl).symm.trans (eq.trans (fromGraph y ⟨y,ys⟩ rfl))
        have same : B.coordinate ⟨x,xs⟩=B.coordinate ⟨y,ys⟩ := funext (fun n=>congrFun both (Sum.inl n))
        exact congrArg (fun z : S=>z.val) (B.coordinate_injective same)
      · exact (diff xs ys eq).elim
    · by_cases ys : y∈S
      · exact (diff ys xs eq.symm).elim
      · obtain ⟨i,a,xa,ri⟩ := face_at x xs
        obtain ⟨j,b,yb,rj⟩ := face_at y ys
        have both := (fromDisk x i a xa).symm.trans (eq.trans (fromDisk y j b yb))
        have ij : i=j := by
          by_contra different
          have read := congrFun both (Sum.inr i)
          change (1-‖a.val‖)*actualNativeWireCoordinateUnit i i=
            (1-‖b.val‖)*actualNativeWireCoordinateUnit j i at read
          rw [actualNativeWireCoordinateUnit_self,mul_one,actualNativeWireCoordinateUnit_of_ne different,mul_zero] at read
          linarith only [ri,read]
        subst j
        have normEq : ‖a.val‖=‖b.val‖ := by
          have read := congrFun both (Sum.inr i)
          change (1-‖a.val‖)*actualNativeWireCoordinateUnit i i=
            (1-‖b.val‖)*actualNativeWireCoordinateUnit i i at read
          simp only [actualNativeWireCoordinateUnit_self,mul_one] at read
          linarith only [read]
        have ab : a=b := by
          apply Subtype.ext
          by_cases az : a.val=0
          · have bz : b.val=0 := by
              rw [az,norm_zero] at normEq
              exact norm_eq_zero.mp normEq.symm
            exact az.trans bz.symm
          · have bz : b.val≠0 := by
              intro no
              rw [no,norm_zero] at normEq
              exact az (norm_eq_zero.mp normEq)
            let A := actualRoundAngularRadialDirection a.val az
            let C := actualRoundAngularRadialDirection b.val bz
            have codeEq : B.coordinate (F.boundaryPoint i A)=B.coordinate (F.boundaryPoint i C) := by
              funext n
              have read := congrFun both (Sum.inl n)
              change actualRoundAngularRadialExtension (fun p=>B.coordinate (F.boundaryPoint i p) n) a.val=
                actualRoundAngularRadialExtension (fun p=>B.coordinate (F.boundaryPoint i p) n) b.val at read
              simp only [actualRoundAngularRadialExtension,dif_neg az,dif_neg bz] at read
              rw [normEq] at read
              exact mul_left_cancel₀ (norm_pos_iff.mpr bz).ne' read
            have dirs : A=C := F.native_boundaryPoint_injective i (B.coordinate_injective codeEq)
            calc
              a.val=‖a.val‖ • A.val := (actual_round_angular_direction_recovers_the_same_original_positive_ray a.val az).symm
              _=‖b.val‖ • C.val := by rw [normEq,dirs]
              _=b.val := actual_round_angular_direction_recovers_the_same_original_positive_ray b.val bz
        exact xa.symm.trans ((congrArg (fun z=>((F.nativeDisk i).disk z).val) ab).trans yb)
  exact ⟨⟨coordinate,exactG,exactD,c,inj⟩⟩

end ActualNativeAngularRoundDiskCensus

#print axioms ActualNativeAngularRoundDiskCensus.the_same_boundary_point_has_literally_its_single_graph_barycentric_read_on_every_incident_disk
#print axioms ActualNativeAngularRoundDiskCensus.the_actual_original_angular_carrier_has_its_one_continuous_injective_whole_fan_map

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
