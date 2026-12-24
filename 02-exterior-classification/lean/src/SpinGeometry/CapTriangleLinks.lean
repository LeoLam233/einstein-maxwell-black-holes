import C30RSeatSpin.ApexLink

/-! Each triangular face through the actual added end has a two-point
geometric link. It is a link in the very same eight-tetrahedron cap,
not a second incidence file. Its two points carry the opposite signed
vertices on the one unused physical axis. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped BigOperators
noncomputable section
abbrev Pr := Option ActualSpinOctaVertex
abbrev capK := coneCells actualSpinOctahedralComplex
def missing (σ:Ix3→Bool) (k:Ix3) : Finset Pr := (octTetra σ).erase (some (k,σ k))

theorem missing_member (σ:Ix3→Bool) (k i:Ix3) (b:Bool) :
    some (i,b)∈missing σ k ↔ i≠k ∧ σ i=b := by
  rw [missing,Finset.mem_erase,octTetra,coneFace_some,oct_face_mem]
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨fun eq=>ne ?_,h⟩
    subst i
    rw [h]
  · rintro ⟨ik,h⟩
    exact ⟨fun h0=>ik (congrArg Prod.fst (Option.some.inj h0)),h⟩

theorem each_apical_triangle_is_a_single_axis_deletion
    (t:Finset Pr) (ht:t∈capK) (rank:t.card=3) (ap:none∈t) :
    ∃σ k,t=missing σ k := by
  obtain ⟨σ,sub⟩:=(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra t).1 ht
  have n:((octTetra σ)\t).card=1:=by rw [Finset.card_sdiff_of_subset sub,oct_tetra_size,rank]
  obtain ⟨w,ew⟩:=Finset.card_eq_one.mp n
  have inc:w∈(octTetra σ)\t := by rw [ew];simp
  obtain ⟨hit,notIn⟩:=Finset.mem_sdiff.mp inc
  cases w with
  | none => exact (notIn ap).elim
  | some pair =>
    rcases pair with ⟨k,b⟩
    have read:σ k=b:=(oct_face_mem σ _ _).1 ((coneFace_some _ _).1 hit)
    refine ⟨σ,k,?_⟩
    ext j
    change j∈t ↔ j∈(octTetra σ).erase (some (k,σ k))
    rw [read,Finset.mem_erase]
    constructor
    · intro inside
      exact ⟨fun e=>notIn (e ▸ inside),sub inside⟩
    · rintro ⟨ne,js⟩
      by_contra no
      have left:j∈(octTetra σ)\t:=Finset.mem_sdiff.mpr ⟨js,no⟩
      exact ne (Finset.mem_singleton.mp (ew ▸ left))

theorem cells_of_the_apical_triangle_link (σ:Ix3→Bool) (k:Ix3) (t:Finset Pr) :
    t∈geometricLink capK (missing σ k) ↔ ∃b:Bool,t⊆{some (k,b)} := by
  constructor
  · rintro ⟨ds,un⟩
    obtain ⟨τ,sub⟩:=(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra _).1 un
    have kept (i:Ix3) (ne:i≠k) : τ i=σ i :=
      (oct_face_mem _ _ _).1 ((coneFace_some _ _).1 (sub (Finset.mem_union_right _
        ((missing_member σ k i _).2 ⟨ne,rfl⟩))))
    refine ⟨τ k,?_⟩
    intro z hz
    have inc:=sub (Finset.mem_union_left _ hz)
    cases z with
    | none =>
      exact (Finset.disjoint_left.mp ds hz (by simp [missing,octTetra,coneFace])).elim
    | some p =>
      rcases p with ⟨i,b⟩
      have val:τ i=b := (oct_face_mem _ _ _).1 ((coneFace_some _ _).1 inc)
      by_cases eq:i=k
      · subst i
        simp [val]
      · exact (Finset.disjoint_left.mp ds hz ((missing_member σ k i b).2 ⟨eq,(kept i eq).symm.trans val⟩)).elim
  · rintro ⟨b,sub⟩
    let τ:=Function.update σ k b
    refine ⟨Finset.disjoint_left.mpr ?_,(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra _).2 ⟨τ,?_⟩⟩
    · intro z hz ht
      have h:=Finset.mem_singleton.mp (sub hz)
      subst z
      exact ((missing_member σ k k b).1 ht).1 rfl
    · intro z inc
      rcases Finset.mem_union.mp inc with old|new
      · have eq:=Finset.mem_singleton.mp (sub old)
        subst z
        exact (coneFace_some _ _).2 ((oct_face_mem τ _ _).2 (Function.update_self ..))
      · cases z with
        | none =>exact Finset.mem_insert_self _ _
        | some p =>
          rcases p with ⟨i,b'⟩
          obtain ⟨ne,v⟩:=(missing_member σ k i b').1 new
          exact (coneFace_some _ _).2 ((oct_face_mem τ _ _).2 (by simpa [τ,Function.update_of_ne ne] using v))

def unitVertex (j:Pr) : Pr→ℝ := fun y=>if y=j then 1 else 0

theorem point_in_singleton_is_its_one_vertex (j:Pr) (x:Pr→ℝ) (t:Finset Pr)
    (sub:t⊆{j}) (inT:x∈actualSpinClosedBarycentricSimplex t) : x=unitVertex j := by
  obtain ⟨_,total,out⟩:=inT
  have off:∀i,i≠j→x i=0:=fun i ne=>out i (fun inc=>ne (Finset.mem_singleton.mp (sub inc)))
  have single:(∑i,x i)=x j := by
    apply Finset.sum_eq_single j
    · intro i _ ne;exact off i ne
    · simp
  have one:x j=1:=single.symm.trans total
  funext i
  by_cases ij:i=j
  · subst i;simp [unitVertex,one]
  · simp [unitVertex,ij,off i ij]

theorem actual_interior_triangle_link_is_its_two_opposite_physical_angular_vertices
    (t:Finset Pr) (ht:t∈capK) (rank:t.card=3) (ap:none∈t) :
    ∃ k:Ix3,∃e:Bool ≃ actualSpinBarycentricUnderlying (geometricLink capK t),
      ∀b,(e b).val=unitVertex (some (k,b)) := by
  classical
  obtain ⟨σ,k,rfl⟩:=each_apical_triangle_is_a_single_axis_deletion t ht rank ap
  let G:=geometricLink capK (missing σ k)
  have vertex (b:Bool) : unitVertex (some (k,b))∈actualSpinBarycentricUnderlying G := by
    let j:Pr:=some (k,b)
    refine ⟨{j},(cells_of_the_apical_triangle_link σ k _).2 ⟨b,Finset.Subset.rfl⟩,?_,?_,?_⟩
    · intro i;simp only [unitVertex];split<;>norm_num
    · simp [unitVertex]
    · intro i absent
      have ne:i≠j:=fun eq=>absent (eq ▸ Finset.mem_singleton_self _)
      simp [unitVertex,show i≠some (k,b) from ne]
  let f:=fun b:Bool=>(⟨unitVertex (some (k,b)),vertex b⟩:actualSpinBarycentricUnderlying G)
  have inject:Injective f:=by
    intro a b eq
    by_contra ne
    have v:=congrFun (congrArg Subtype.val eq) (some (k,a))
    change unitVertex (some (k,a)) (some (k,a))=unitVertex (some (k,b)) (some (k,a)) at v
    simpa [unitVertex,ne] using v
  have onto:Surjective f:=by
    intro v
    obtain ⟨s,inc,pt⟩:=v.property
    obtain ⟨b,sub⟩:=(cells_of_the_apical_triangle_link σ k s).1 inc
    exact ⟨b,Subtype.ext (point_in_singleton_is_its_one_vertex (some (k,b)) v.val s sub pt).symm⟩
  exact ⟨k,Equiv.ofBijective f ⟨inject,onto⟩,fun _=>rfl⟩

#print axioms each_apical_triangle_is_a_single_axis_deletion
#print axioms actual_interior_triangle_link_is_its_two_opposite_physical_angular_vertices
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin