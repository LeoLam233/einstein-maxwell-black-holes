import C30RSeatSpin.CapTriangleLinks

/-! The four allowed signed vertices around an actual radial cap edge
give the connected geometric circle link required by the ranked spin
interface. All paths below stay inside the geometric link realization. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology Tod4
open scoped Topology BigOperators
noncomputable section

def capEdge (i:Ix3) (b:Bool) : Finset Pr := {none,some (i,b)}

theorem true_simplex_convex (s:Finset Pr) : Convex ℝ (actualSpinClosedBarycentricSimplex s) := by
  intro x hx y hy a b ha hb ab
  refine ⟨fun j=>add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)),?_,?_⟩
  · change (∑j,(a*x j+b*y j))=1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx.2.1,hy.2.1,mul_one,mul_one,ab]
  · intro j no
    change a*x j+b*y j=0
    rw [hx.2.2 j no,hy.2.2 j no,mul_zero,mul_zero,zero_add]

theorem sharing_a_true_closed_cell_joins_points_in_the_actual_link
    (G:Set (Finset Pr)) (s:Finset Pr) (hs:s∈G)
    (v w:actualSpinBarycentricUnderlying G)
    (pv:v.val∈actualSpinClosedBarycentricSimplex s) (pw:w.val∈actualSpinClosedBarycentricSimplex s) :
    Joined v w := by
  let g:(actualSpinClosedBarycentricSimplex s)→actualSpinBarycentricUnderlying G :=
    fun y=>⟨y.val,s,hs,y.property⟩
  have c:Continuous g:=continuous_subtype_val.subtype_mk _
  letI : PathConnectedSpace (actualSpinClosedBarycentricSimplex s):=
    isPathConnected_iff_pathConnectedSpace.mp ((true_simplex_convex s).isPathConnected ⟨v.val,pv⟩)
  exact (PathConnectedSpace.joined (⟨v.val,pv⟩:actualSpinClosedBarycentricSimplex s)
    (⟨w.val,pw⟩:actualSpinClosedBarycentricSimplex s)).map c

theorem unit_in_any_recorded_face (j:Pr) (s:Finset Pr) (inc:j∈s) :
    unitVertex j∈actualSpinClosedBarycentricSimplex s := by
  refine ⟨fun i=>by simp only [unitVertex];split<;>norm_num,by simp [unitVertex],?_⟩
  intro i no
  have ne:i≠j:=fun h=>no (h ▸ inc)
  simp [unitVertex,ne]

theorem disjoint_free_signed_axes_make_a_true_edge_in_the_radial_link
    (i j k:Ix3) (b d e:Bool) (ji:j≠i) (ki:k≠i) (jk:j≠k) :
    ({some (j,d),some (k,e)}:Finset Pr)∈geometricLink capK (capEdge i b) := by
  let σ:=fun m:Ix3=>if m=j then d else if m=k then e else b
  have face (a:Ix3) (z:Bool) (h:σ a=z) :
      some (a,z)∈octTetra σ := (coneFace_some _ _).2 ((oct_face_mem σ a z).2 h)
  refine ⟨?_,(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra _).2 ⟨σ,?_⟩⟩
  · simp [capEdge,Ne.symm ji,Ne.symm ki]
  · intro z hz
    rcases Finset.mem_union.mp hz with l|r
    · simp only [Finset.mem_insert,Finset.mem_singleton] at l
      rcases l with rfl|rfl
      · exact face j d (by simp [σ])
      · exact face k e (by simp [σ,Ne.symm jk])
    · change z∈({none,some (i,b)}:Finset Pr) at r
      simp only [Finset.mem_insert,Finset.mem_singleton] at r
      rcases r with rfl|rfl
      · exact Finset.mem_insert_self _ _
      · exact face i b (by simp [σ,Ne.symm ji,Ne.symm ki])

theorem only_free_angular_axes_occur_in_the_radial_link (i:Ix3) (b:Bool) (s:Finset Pr)
    (hs:s∈geometricLink capK (capEdge i b)) {a:Pr} (as:a∈s) :
    ∃j:Ix3,∃d:Bool,j≠i ∧ a=some (j,d) := by
  obtain ⟨dis,un⟩:=hs
  obtain ⟨σ,sub⟩:=(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra _).1 un
  have core : σ i=b := (oct_face_mem σ i b).1 ((coneFace_some _ _).1
    (sub (Finset.mem_union_right _ (show some (i,b)∈capEdge i b from by simp [capEdge]))))
  cases a with
  | none =>exact (Finset.disjoint_left.mp dis as (Finset.mem_insert_self _ _)).elim
  | some p =>
    rcases p with ⟨j,d⟩
    refine ⟨j,d,?_,rfl⟩
    intro eq
    subst j
    have d0:σ i=d:=(oct_face_mem σ i d).1 ((coneFace_some _ _).1 (sub (Finset.mem_union_left _ as)))
    have db:d=b:=d0.symm.trans core
    exact Finset.disjoint_left.mp dis as (by simp [capEdge,db])

theorem two_free_axes (i:Ix3) : ∃j k:Ix3,j≠i ∧ k≠i ∧ j≠k := by
  revert i
  decide

def atVertex {G:Set (Finset Pr)} {j:Pr} (hj:unitVertex j∈actualSpinBarycentricUnderlying G) :
    actualSpinBarycentricUnderlying G := ⟨_,hj⟩

theorem complete_actual_radial_edge_link_is_path_connected (i:Ix3) (b:Bool) :
    PathConnectedSpace (actualSpinBarycentricUnderlying (geometricLink capK (capEdge i b))) := by
  classical
  let G:=geometricLink capK (capEdge i b)
  obtain ⟨j,k,ji,ki,jk⟩:=two_free_axes i
  have pair (v w:Ix3) (d e:Bool) (vi:v≠i) (wi:w≠i) (vw:v≠w) :=
    disjoint_free_signed_axes_make_a_true_edge_in_the_radial_link i v w b d e vi wi vw
  have belongs (v:Ix3) (d:Bool) (vi:v≠i):unitVertex (some (v,d))∈actualSpinBarycentricUnderlying G := by
    by_cases vj:v=j
    · subst v
      refine ⟨_,pair j k d false ji ki jk,unit_in_any_recorded_face _ _ (Finset.mem_insert_self _ _)⟩
    · refine ⟨_,pair v j d false vi ji vj,unit_in_any_recorded_face _ _ (Finset.mem_insert_self _ _)⟩
  let node:=fun (v:Ix3) (d:Bool) (vi:v≠i)=>atVertex (belongs v d vi)
  have segment (v w:Ix3) (d e:Bool) (vi:v≠i) (wi:w≠i) (vw:v≠w) :
      Joined (node v d vi) (node w e wi) := by
    apply sharing_a_true_closed_cell_joins_points_in_the_actual_link G _ (pair v w d e vi wi vw)
    · exact unit_in_any_recorded_face _ _ (Finset.mem_insert_self _ _)
    · exact unit_in_any_recorded_face _ _ (by simp)
  let anchor:=node j false ji
  have toAnchor (v:actualSpinBarycentricUnderlying G):Joined v anchor := by
    obtain ⟨s,inc,pt⟩:=v.property
    have sn:s.Nonempty:=by
      by_contra empty
      have off:∀l,v.val l=0:=fun l=>pt.2.2 l (fun h=>empty ⟨l,h⟩)
      have total:=pt.2.1
      simp [off] at total
    obtain ⟨a,ins⟩:=sn
    obtain ⟨m,d,mi,rfl⟩:=only_free_angular_axes_occur_in_the_radial_link i b s inc ins
    have atNode:Joined v (node m d mi) := sharing_a_true_closed_cell_joins_points_in_the_actual_link G s inc v _
      pt (unit_in_any_recorded_face _ _ ins)
    apply atNode.trans
    by_cases mj:m=j
    · subst m
      exact (segment j k d false ji ki jk).trans (segment k j false false ki ji (Ne.symm jk))
    · exact segment m j d false mi ji mj
  exact ⟨⟨anchor⟩,fun p q=>(toAnchor p).trans (toAnchor q).symm⟩

#print axioms true_simplex_convex
#print axioms complete_actual_radial_edge_link_is_path_connected
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin