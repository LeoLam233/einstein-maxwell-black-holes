import C30RSeatSpin.OriginalPhysicalTheActualNativeAngularContourNetworkHasOnlyFinitelyManyPlanarComplementaryFacesR4
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-! A finite set of true vertices cannot disconnect the original angular
surface. A punctured open physical chart ball is connected via the
actual ball homeomorphism of the two-dimensional model. The two
competing open sets therefore do not separate at a removed vertex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

private theorem original_plane_has_model_rank_above_one : 1<Module.rank ℝ E := by
  rw [←Module.finrank_eq_rank]
  change 1<(Module.finrank ℝ (ℝ×ℝ) : Cardinal)
  rw [Module.finrank_prod,Module.finrank_self]
  norm_num

theorem the_same_true_punctured_open_angular_plane_ball_is_connected
    (c : E) (r : ℝ) (hr : 0<r) :
    IsConnected (ball c r \ {c}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have source : e.source=univ := OpenPartialHomeomorph.univBall_source c r
  have target : e.target=ball c r := OpenPartialHomeomorph.univBall_target c hr
  have centre : e 0=c := OpenPartialHomeomorph.univBall_apply_zero c r
  have image : e '' (({0}:Set E)ᶜ)=ball c r \ {c} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have xs : x∈e.source := by rw [source]; trivial
      refine ⟨target ▸ e.map_source xs,?_⟩
      intro eq
      have eq' : e x=e 0 := (mem_singleton_iff.mp eq).trans centre.symm
      exact hx (mem_singleton_iff.mpr (e.injOn xs (source.symm ▸ mem_univ _) eq'))
    · rintro ⟨yb,yc⟩
      have yt : y∈e.target := target.symm ▸ yb
      refine ⟨e.symm y,?_,e.right_inv yt⟩
      intro hz
      exact yc (mem_singleton_iff.mpr ((e.right_inv yt).symm.trans
        ((congrArg e (mem_singleton_iff.mp hz)).trans centre)))
  have f : Continuous e := OpenPartialHomeomorph.continuous_univBall c r
  have connected := (isConnected_compl_singleton_of_one_lt_rank original_plane_has_model_rank_above_one (0:E)).image e f.continuousOn
  rwa [image] at connected

theorem the_actual_angular_point_has_a_true_punctured_connected_room_in_every_own_open_neighbourhood
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (p : X) (U : Set X) (op : IsOpen U) (hu : p∈U) :
    ∃ N : Set X,IsOpen N ∧ p∈N ∧ N⊆U ∧ IsConnected (N \ {p}) := by
  let e := (chartAt E p).restr U
  have source : e.source=(chartAt E p).source∩U := (chartAt E p).restr_source' U op
  have ps : p∈e.source := source.symm ▸ ⟨mem_chart_source E p,hu⟩
  obtain ⟨r,hr,small⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source ps)
  let N := e.source ∩ e ⁻¹' ball (e p) r
  have nO : IsOpen N := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have inN : p∈N := ⟨ps,mem_ball_self hr⟩
  have nU : N⊆U := fun _ h=>(source ▸ h.1).2
  have same : e.symm '' (ball (e p) r \ {e p})=N \ {p} := by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩
      have yt := small hy.1
      have read := e.right_inv yt
      have sameBall : e (e.symm y)∈ball (e p) r := by rw [read]; exact hy.1
      refine ⟨⟨e.map_target yt,sameBall⟩,?_⟩
      intro eq
      exact hy.2 (mem_singleton_iff.mpr (read.symm.trans (congrArg e (mem_singleton_iff.mp eq))))
    · rintro ⟨qN,qP⟩
      refine ⟨e q,⟨qN.2,?_⟩,e.left_inv qN.1⟩
      intro h
      exact qP (mem_singleton_iff.mpr (e.injOn qN.1 ps (mem_singleton_iff.mp h)))
  have connected := (the_same_true_punctured_open_angular_plane_ball_is_connected (e p) r hr).image
    e.symm (e.continuousOn_symm.mono (fun _ h=>small h.1))
  rw [same] at connected
  exact ⟨N,nO,inN,nU,connected⟩

theorem the_same_true_open_preconnected_angular_region_survives_deleting_one_physical_point
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (U : Set X) (openU : IsOpen U) (pre : IsPreconnected U) (p : X) (hp : p∈U) :
    IsPreconnected (U \ {p}) := by
  obtain ⟨N,no,np,nU,near⟩ := the_actual_angular_point_has_a_true_punctured_connected_room_in_every_own_open_neighbourhood
    p U openU hp
  let O := U \ {p}
  have Oo : IsOpen O := openU.sdiff isClosed_singleton
  intro A B ao bo cover meetA meetB
  by_contra empty
  let L := O∩A
  let R := O∩B
  have lo : IsOpen L := Oo.inter ao
  have ro : IsOpen R := Oo.inter bo
  have separate : Disjoint L R := Set.disjoint_left.mpr
    (fun x a b=>empty ⟨x,a.1,a.2,b.2⟩)
  have span : O⊆L∪R := fun x h=>(cover h).elim (fun a=>Or.inl ⟨h,a⟩) (fun b=>Or.inr ⟨h,b⟩)
  obtain ⟨x,hx,a⟩ := meetA
  obtain ⟨y,hy,b⟩ := meetB
  have localIn : N \ {p}⊆O := fun _ z=>⟨nU z.1,z.2⟩
  have avail : N \ {p}⊆L∪R := localIn.trans span
  obtain ⟨z,hz⟩ := near.1
  rcases avail hz with zL|zR
  · have oneSide := near.isPreconnected.subset_left_of_subset_union lo ro separate avail ⟨z,hz,zL⟩
    have sep : Disjoint (L∪N) R := Set.disjoint_left.mpr (by
      intro w left right
      rcases left with inL|atN
      · exact Set.disjoint_left.mp separate inL right
      · exact Set.disjoint_left.mp separate (oneSide ⟨atN,right.1.2⟩) right)
    have full : U⊆(L∪N)∪R := by
      intro w hw
      by_cases eq : w=p
      · exact Or.inl (Or.inr (eq.symm ▸ np))
      · exact (span ⟨hw,eq⟩).elim (fun l=>Or.inl (Or.inl l)) Or.inr
    have stay := pre.subset_left_of_subset_union (lo.union no) ro sep full ⟨x,hx.1,Or.inl ⟨hx,a⟩⟩
    exact Set.disjoint_left.mp sep (stay hy.1) ⟨hy,b⟩
  · have oneSide := near.isPreconnected.subset_left_of_subset_union ro lo separate.symm
      (by rwa [union_comm]) ⟨z,hz,zR⟩
    have sep : Disjoint (R∪N) L := Set.disjoint_left.mpr (by
      intro w right left
      rcases right with inR|atN
      · exact Set.disjoint_left.mp separate left inR
      · exact Set.disjoint_left.mp separate left (oneSide ⟨atN,left.1.2⟩))
    have full : U⊆(R∪N)∪L := by
      intro w hw
      by_cases eq : w=p
      · exact Or.inl (Or.inr (eq.symm ▸ np))
      · exact (span ⟨hw,eq⟩).elim Or.inr (fun r=>Or.inl (Or.inl r))
    have stay := pre.subset_left_of_subset_union (ro.union no) lo sep full ⟨y,hy.1,Or.inl ⟨hy,b⟩⟩
    exact Set.disjoint_left.mp sep (stay hx.1) ⟨hx,a⟩

theorem the_same_connected_original_angular_surface_remains_preconnected_after_deleting_any_finite_set_of_actual_vertices
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [PreconnectedSpace X]
    (Z : Set X) (finite : Z.Finite) :
    IsPreconnected Zᶜ := by
  classical
  induction Z, finite using Set.Finite.induction_on with
  | empty => simpa only [compl_empty] using (isPreconnected_univ : IsPreconnected (univ : Set X))
  | @insert p P notP small prev =>
    have eq : (insert p P)ᶜ=Pᶜ \ {p} := by
      ext x
      simp only [mem_compl_iff,mem_insert_iff,not_or,mem_diff,mem_singleton_iff]
      exact and_comm
    rw [eq]
    exact the_same_true_open_preconnected_angular_region_survives_deleting_one_physical_point Pᶜ
      small.isClosed.isOpen_compl prev p notP

#print axioms the_same_true_punctured_open_angular_plane_ball_is_connected
#print axioms the_actual_angular_point_has_a_true_punctured_connected_room_in_every_own_open_neighbourhood
#print axioms the_same_connected_original_angular_surface_remains_preconnected_after_deleting_any_finite_set_of_actual_vertices
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
