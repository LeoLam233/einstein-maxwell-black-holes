import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! An elementary two-open simply-connected gluing criterion adequate
for inserting one genuine spherical cap. Choose an actual path from
one overlap point to each point, using the overlap for shared points.
In every short subpath the two spokes and the short subpath lie in
one simply connected open. The relation expressing this equality of
path classes propagates on the connected unit interval. This proof
needs no global presentation of the fundamental group or mesh of
the exterior. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Topology Filter Metric unitInterval
open Path.Homotopic.Quotient
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11800000

variable {X : Type*} [TopologicalSpace X]

private theorem actualSpinPathsWithinOneSimplyConnectedOpen {S : Set X}
    (h : IsSimplyConnected S) {x y : X} {p q : Path x y}
    (hp : range p⊆S) (hq : range q⊆S) : Path.Homotopic p q := by
  letI := h.simplyConnectedSpace
  have xs : x∈S := hp ⟨0,p.source⟩
  have ys : y∈S := hp ⟨1,p.target⟩
  let a : S := ⟨x,xs⟩
  let b : S := ⟨y,ys⟩
  let P (r : Path x y) (hr : range r⊆S) : Path a b :=
    { toFun := fun t=>⟨r t,hr (mem_range_self t)⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  have K := (SimplyConnectedSpace.paths_homotopic (P p hp) (P q hq)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(S,X))
  have pe : (P p hp).map continuous_subtype_val=p := Path.ext rfl
  have qe : (P q hq).map continuous_subtype_val=q := Path.ext rfl
  change Path.Homotopic ((P p hp).map continuous_subtype_val) ((P q hq).map continuous_subtype_val) at K
  rwa [pe,qe] at K

private theorem actualSpinShortSubintervalInBall {s t : I} {r : ℝ}
    (sr : 0<r) (st : t∈ball s r) : uIcc s t⊆ball s r := by
  intro u hu
  change dist (t:ℝ) (s:ℝ)<r at st
  change dist (u:ℝ) (s:ℝ)<r
  rw [Real.dist_eq,abs_lt] at st ⊢
  rcases le_total s t with h|h
  · have H : s≤u ∧ u≤t := by simpa only [uIcc_of_le h,mem_Icc] using hu
    change (s:ℝ)≤(u:ℝ) ∧ (u:ℝ)≤(t:ℝ) at H
    exact ⟨by linarith only [sr,H.1],by linarith only [st.2,H.2]⟩
  · have H : t≤u ∧ u≤s := by simpa only [uIcc_of_ge h,mem_Icc] using hu
    change (t:ℝ)≤(u:ℝ) ∧ (u:ℝ)≤(s:ℝ) at H
    exact ⟨by linarith only [st.1,H.1],by linarith only [sr,H.2]⟩

private theorem actualSpinSpokeCast {o : X} (r : ∀ x,Path o x) {a b : X} (h : a=b) :
    (r b).cast rfl h=r a := by subst b; rfl

theorem actual_spin_two_open_simply_connected_sets_with_connected_overlap_make_their_entire_union_simply_connected
    {U V : Set X} (Uo : IsOpen U) (Vo : IsOpen V)
    (cover : U∪V=univ) (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (overlap : IsPathConnected (U∩V)) : SimplyConnectedSpace X := by
  classical
  obtain ⟨o,ho⟩ := overlap.nonempty
  have own (x : X) : x∈U ∨ x∈V := show x∈U∪V from cover.symm ▸ mem_univ x
  have R : ∀x,∃q : Path o x,(x∈U→ range q⊆U) ∧ (x∈V→ range q⊆V) := by
    intro x
    by_cases a : x∈U
    · by_cases b : x∈V
      · let J := overlap.joinedIn o ho x ⟨a,b⟩
        exact ⟨J.somePath,fun _=>Set.range_subset_iff.mpr (fun t=>(J.somePath_mem t).1),
          fun _=>Set.range_subset_iff.mpr (fun t=>(J.somePath_mem t).2)⟩
      · let J := hU.isPathConnected.joinedIn o ho.1 x a
        exact ⟨J.somePath,fun _=>Set.range_subset_iff.mpr (fun t=>J.somePath_mem t),fun hx=>(b hx).elim⟩
    · have b : x∈V := (own x).resolve_left a
      let J := hV.isPathConnected.joinedIn o ho.2 x b
      exact ⟨J.somePath,fun hx=>(a hx).elim,fun _=>Set.range_subset_iff.mpr (fun t=>J.somePath_mem t)⟩
  choose r reg using R
  let pc : PathConnectedSpace X :=
    ⟨⟨o⟩,fun x y=>⟨(r x).symm.trans (r y)⟩⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨pc,?_⟩
  intro x γ
  let P (s t : I) : Prop :=
    (Path.Homotopic.Quotient.mk (r (γ s))).trans (Path.Homotopic.Quotient.mk (γ.subpath s t)) =
      Path.Homotopic.Quotient.mk (r (γ t))
  have transit : IsTrans I P := by
    constructor
    intro s t v h₁ h₂
    change (Path.Homotopic.Quotient.mk (r (γ s))).trans
      (Path.Homotopic.Quotient.mk (γ.subpath s v))=Path.Homotopic.Quotient.mk (r (γ v))
    rw [←Path.Homotopic.mk_subpath_trans_mk_subpath γ s t v,←Path.Homotopic.Quotient.trans_assoc]
    exact (congrArg (fun q : Path.Homotopic.Quotient o (γ t)=>q.trans (Path.Homotopic.Quotient.mk (γ.subpath t v))) h₁).trans h₂
  have near (s : I) : ∀ᶠ t in 𝓝 s,P s t ∧ P t s := by
    have chooseRoom : ∃ W : Set X,IsOpen W ∧ IsSimplyConnected W ∧ γ s∈W ∧
        ∀ y∈W,range (r y)⊆W := by
      rcases own (γ s) with a|b
      · exact ⟨U,Uo,hU,a,fun y hy=>(reg y).1 hy⟩
      · exact ⟨V,Vo,hV,b,fun y hy=>(reg y).2 hy⟩
    obtain ⟨W,wo,ws,as,spoke⟩:=chooseRoom
    obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp ((wo.preimage γ.continuous).mem_nhds as)
    filter_upwards [Metric.ball_mem_nhds s ep] with t ht
    have bt : γ t∈W := inside ht
    have trace : ∀ (a b : I),γ a∈W→γ b∈W→uIcc a b⊆γ ⁻¹' W→P a b := by
      intro a b aW bW ab
      have hp : range ((r (γ a)).trans (γ.subpath a b))⊆W := by
        rw [Path.trans_range,Path.range_subpath]
        exact union_subset (spoke _ aW) (Set.image_subset_iff.mpr ab)
      have Q := actualSpinPathsWithinOneSimplyConnectedOpen ws hp (spoke _ bW)
      change (Path.Homotopic.Quotient.mk (r (γ a))).trans
        (Path.Homotopic.Quotient.mk (γ.subpath a b))=Path.Homotopic.Quotient.mk (r (γ b))
      rw [←Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.mpr Q
    have small : uIcc s t⊆γ ⁻¹' W := (actualSpinShortSubintervalInBall ep ht).trans inside
    exact ⟨trace s t as bt small,trace t s bt as (by rwa [uIcc_comm])⟩
  have full : P 0 1 := PreconnectedSpace.induction₂' P near transit 0 1
  have H : Path.Homotopic ((r (γ 0)).trans (γ.subpath 0 1)) (r (γ 1)) := by
    apply Path.Homotopic.Quotient.eq.mp
    rw [Path.Homotopic.Quotient.mk_trans]
    exact full
  have H' := H.pathCast rfl γ.target.symm
  have sc : (γ.subpath 0 1).cast γ.source.symm γ.target.symm=γ := by
    rw [γ.subpath_zero_one]
    ext t
    rfl
  have pc' : ((r (γ 0)).trans (γ.subpath 0 1)).cast rfl γ.target.symm=(r x).trans γ := by
    rw [Path.cast_trans _ _ rfl γ.source.symm γ.target.symm,actualSpinSpokeCast,sc]
  rw [pc',actualSpinSpokeCast] at H'
  have E : (Path.Homotopic.Quotient.mk (r x)).trans (Path.Homotopic.Quotient.mk γ)=
      Path.Homotopic.Quotient.mk (r x) := by
    rw [←Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr H'
  let a := Path.Homotopic.Quotient.mk (r x)
  let b := Path.Homotopic.Quotient.mk γ
  have E' : a.trans b=a := E
  have done : b=Path.Homotopic.Quotient.refl x := by
    calc
      b=(Path.Homotopic.Quotient.refl x).trans b := (Path.Homotopic.Quotient.refl_trans b).symm
      _=(a.symm.trans a).trans b := by rw [Path.Homotopic.Quotient.symm_trans]
      _=a.symm.trans (a.trans b) := Path.Homotopic.Quotient.trans_assoc _ _ _
      _=Path.Homotopic.Quotient.refl x := by rw [E',Path.Homotopic.Quotient.symm_trans]
  exact Path.Homotopic.Quotient.eq.mp done

#print axioms actual_spin_two_open_simply_connected_sets_with_connected_overlap_make_their_entire_union_simply_connected
end
end EMClassification.Tod3.SpinObstruction
