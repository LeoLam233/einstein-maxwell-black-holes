import TOD4_GLOBAL_PRIMITIVE_GERMS_R3
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic

namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Intersecting fine rooms sit together inside one genuine old
potential chart, so the transition difference is constant even if
their intersection happens to have several components. -/
private theorem actualAngleConstantAcrossSmallRooms
    {C : Type*} [TopologicalSpace C] (A : LocalPrimitiveCover C)
    (W V : Set C) (c d k : C) (WC : IsPreconnected W) (VC : IsPreconnected V)
    (Wc : W⊆A.U c) (Vd : V⊆A.U d) (Wk : W⊆A.U k) (Vk : V⊆A.U k) :
    ∀ x∈W∩V,∀ y∈W∩V,A.p c x-A.p d x=A.p c y-A.p d y := by
  let f : W→ℝ := fun x=>A.p c x-A.p k x
  let g : V→ℝ := fun x=>A.p d x-A.p k x
  letI : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp WC
  letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp VC
  have fL : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr (fun x=>
    (A.transition c k x.val ⟨Wc x.property,Wk x.property⟩).comp_tendsto
      continuous_subtype_val.continuousAt)
  have gL : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).mpr (fun x=>
    (A.transition d k x.val ⟨Vd x.property,Vk x.property⟩).comp_tendsto
      continuous_subtype_val.continuousAt)
  intro x X y Y
  have hf := fL.apply_eq_of_preconnectedSpace ⟨x,X.1⟩ ⟨y,Y.1⟩
  have hg := gL.apply_eq_of_preconnectedSpace ⟨x,X.2⟩ ⟨y,Y.2⟩
  change A.p c x-A.p k x=A.p c y-A.p k y at hf
  change A.p d x-A.p k x=A.p d y-A.p k y at hg
  linarith only [hf,hg]

private structure ActualFineAngularPrimitiveCover {C : Type*} [TopologicalSpace C] (A : LocalPrimitiveCover C) where
  labels : Finset C
  O : C→Set C
  source : C→C
  opened : ∀ i,IsOpen (O i)
  pays : ∀ i,O i⊆A.U (source i)
  cover : ∀ x,∃ i∈labels,x∈O i
  shift : C→C→ℝ
  exactShift : ∀ i j,∀ x∈O i∩O j,A.p (source i) x-A.p (source j) x=shift i j

private theorem theActualFineAngularPrimitiveCover
    {C : Type*} [MetricSpace C] [CompactSpace C] [LocallyPathConnectedSpace C]
    (A : LocalPrimitiveCover C) : Nonempty (ActualFineAngularPrimitiveCover A) := by
  classical
  obtain ⟨r,rp,R⟩ := lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (univ : Set C))
    A.open_U (fun x _=>mem_iUnion.mpr ⟨x,A.mem_U x⟩)
  choose k kR using (fun x : C=>R x (mem_univ x))
  have chosen (x : C) :
      ∃ W : Set C,IsOpen W ∧ IsPathConnected W ∧ x∈W ∧ W⊆ball x (r/3) := by
    obtain ⟨W,⟨Wo,WX,Wp⟩,WV⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp (ball_mem_nhds x (by positivity : 0<r/3))
    exact ⟨W,Wo,Wp,WX,WV⟩
  choose W Wo Wp Wm Wc using chosen
  have keep (x : C) : W x⊆A.U (k x) := (Wc x).trans
    ((ball_subset_ball (by linarith only [rp] : r/3≤r)).trans (kR x))
  obtain ⟨s,S⟩ := (isCompact_univ : IsCompact (univ : Set C)).elim_finite_subcover W Wo
    (fun x _=>mem_iUnion.mpr ⟨x,Wm x⟩)
  have cover (x : C) : ∃ i∈s,x∈W i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (S (mem_univ x))
    obtain ⟨si,X⟩ := mem_iUnion.mp hi
    exact ⟨i,si,X⟩
  let d (i j : C) : ℝ :=
    if h : (W i∩W j).Nonempty then A.p (k i) h.choose-A.p (k j) h.choose else 0
  refine ⟨⟨s,W,k,Wo,keep,cover,d,?_⟩⟩
  intro i j x X
  let F : (W i∩W j).Nonempty := ⟨x,X⟩
  have Both (l : C) (L : x∈W l) : W l⊆A.U (k x) := by
    intro z Z
    have A := mem_ball.mp (Wc l Z)
    have B := mem_ball.mp (Wc l L)
    have C := dist_triangle z l x
    rw [dist_comm l x] at C
    exact kR x (mem_ball.mpr (by linarith only [A,B,C,rp]))
  have C := actualAngleConstantAcrossSmallRooms A (W i) (W j) (k i) (k j) (k x)
    (Wp i).isConnected.isPreconnected (Wp j).isConnected.isPreconnected (keep i) (keep j) (Both i X.1) (Both j X.2)
    x X F.choose F.choose_spec
  simpa only [d,dif_pos F] using C

/-- A true locally continued physical primitive has no arbitrary real
period group. A single finite set of exact original transition values
contains all of its closed-path displacements in its integer span.
The proof descends the actual lift to a locally constant value modulo
that span. It neither chooses a piecewise smooth replacement path nor
assumes that the original coordinate overlaps are connected. -/
theorem c30rTod5_the_original_compact_angular_primitive_has_a_single_finite_integer_group_for_all_its_closed_path_displacements
    {C : Type*} [MetricSpace C] [CompactSpace C] [LocallyPathConnectedSpace C]
    (A : LocalPrimitiveCover C) :
    ∃ S : Finset ℝ,
      ∀ {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
        (j : X→C) (J : Continuous j) (v : X→ℝ),
        (∀ i x,j x∈A.U i→(fun y=>v y-A.p i (j y))=ᶠ[𝓝 x] fun _=>v x-A.p i (j x))→
        ∀ x y,j x=j y→v x-v y∈AddSubgroup.closure (S : Set ℝ) := by
  classical
  obtain ⟨B⟩ := theActualFineAngularPrimitiveCover A
  let S : Finset ℝ := (B.labels.product B.labels).image (fun k=>B.shift k.1 k.2)
  let G := AddSubgroup.closure (S : Set ℝ)
  let T : Setoid ℝ :=
    { r := fun x y=>x-y∈G
      iseqv := ⟨fun x=>by simpa using G.zero_mem,
        fun {x y} H=>by simpa only [neg_sub] using G.neg_mem H,
        fun {x y z} H K=>by
          have E : x-z=(x-y)+(y-z) := by ring
          exact E ▸ G.add_mem H K⟩ }
  refine ⟨S,?_⟩
  intro X _ _ j J v localRead
  choose room roomLabel roomOwn using B.cover
  let f (x : X) := v x-A.p (B.source (room (j x))) (j x)
  let q (x : X) : Quotient T := Quotient.mk T (f x)
  have lc : IsLocallyConstant q := (IsLocallyConstant.iff_eventually_eq q).mpr (fun x=>by
    let i := room (j x)
    have X : j x∈B.O i := roomOwn (j x)
    have h₁ := J.continuousAt.preimage_mem_nhds ((B.opened i).mem_nhds X)
    filter_upwards [h₁,localRead (B.source i) x (B.pays i X)] with y Y L
    apply Quotient.sound
    let k := room (j y)
    have Yk : j y∈B.O k := roomOwn (j y)
    have e := B.exactShift i k (j y) ⟨Y,Yk⟩
    have M : B.shift i k∈S := Finset.mem_image.mpr
      ⟨(i,k),Finset.mem_product.mpr ⟨roomLabel (j x),roomLabel (j y)⟩,rfl⟩
    change f y-f x∈G
    have e' : f y-f x=B.shift i k := by
      change v y-A.p (B.source k) (j y)-(v x-A.p (B.source i) (j x))=_
      change v y-A.p (B.source i) (j y)=v x-A.p (B.source i) (j x) at L
      linarith only [L,e]
    rw [e']
    exact AddSubgroup.subset_closure M)
  intro x y E
  have E' := Quotient.exact (lc.apply_eq_of_preconnectedSpace x y)
  change f x-f y∈G at E'
  have e : f x-f y=v x-v y := by
    dsimp only [f]
    rw [E]
    ring
  exact e ▸ E'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_compact_angular_primitive_has_a_single_finite_integer_group_for_all_its_closed_path_displacements