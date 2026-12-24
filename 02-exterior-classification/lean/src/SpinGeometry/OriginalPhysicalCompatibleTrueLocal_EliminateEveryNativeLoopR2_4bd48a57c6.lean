import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Put one fixed physical anchor path before the local spoke in each
room. If the resulting paths agree in homotopy on every true overlap,
short subpath transport propagates along any actual loop. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology Filter Metric unitInterval
open Path.Homotopic.Quotient
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {X J : Type*} [TopologicalSpace X]
private theorem actualFamilyPathsWithinOneSimplyConnectedOpen {S : Set X}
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

private theorem actualFamilyShortSubintervalInBall {s t : I} {r : ℝ}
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

private theorem actualFamilySpokeCast {o : X} (r : ∀ x,Path o x) {a b : X} (h : a=b) :
    (r b).cast rfl h=r a := by subst b; rfl

theorem a_true_open_cover_with_simply_connected_rooms_and_compatible_based_native_spokes_gives_actual_simple_connectedness
    (W : J→Set X) (op : ∀ i,IsOpen (W i)) (ws : ∀ i,IsSimplyConnected (W i))
    (cover : ∀ x,∃ i,x∈W i)
    (base : X) (centre : J→X) (lead : ∀ i,Path base (centre i))
    (spoke : ∀ (i : J) (x : X),x∈W i→Path (centre i) x)
    (stay : ∀ i x h,range (spoke i x h)⊆W i)
    (compatible : ∀ i j x (u : x∈W i) (v : x∈W j),
      Path.Homotopic ((lead i).trans (spoke i x u)) ((lead j).trans (spoke j x v))) :
    SimplyConnectedSpace X := by
  classical
  choose lab inLab using cover
  let r (x : X) : Path base x := (lead (lab x)).trans (spoke (lab x) x (inLab x))
  have compares (i : J) (x : X) (hx : x∈W i) :
      Path.Homotopic.Quotient.mk (r x)=
        (Path.Homotopic.Quotient.mk (lead i)).trans (Path.Homotopic.Quotient.mk (spoke i x hx)) := by
    rw [←Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (compatible (lab x) i x (inLab x) hx)
  let pc : PathConnectedSpace X := ⟨⟨base⟩,fun x y=>⟨(r x).symm.trans (r y)⟩⟩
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
    exact (congrArg (fun q : Path.Homotopic.Quotient base (γ t)=>q.trans (Path.Homotopic.Quotient.mk (γ.subpath t v))) h₁).trans h₂
  have near (s : I) : ∀ᶠ t in 𝓝 s,P s t ∧ P t s := by
    let i := lab (γ s)
    have as : γ s∈W i := inLab (γ s)
    obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp (((op i).preimage γ.continuous).mem_nhds as)
    filter_upwards [Metric.ball_mem_nhds s ep] with t ht
    have bt : γ t∈W i := inside ht
    have trace : ∀ (a b : I),γ a∈W i→γ b∈W i→uIcc a b⊆γ ⁻¹' W i→P a b := by
      intro a b aW bW ab
      have hp : range ((spoke i (γ a) aW).trans (γ.subpath a b))⊆W i := by
        rw [Path.trans_range,Path.range_subpath]
        apply union_subset (stay i _ aW)
        intro z hz
        obtain ⟨v,hv,read⟩ := hz
        exact read ▸ ab hv
      have hl := actualFamilyPathsWithinOneSimplyConnectedOpen (ws i) hp (stay i _ bW)
      have hm : (Path.Homotopic.Quotient.mk (spoke i (γ a) aW)).trans
          (Path.Homotopic.Quotient.mk (γ.subpath a b))=
          Path.Homotopic.Quotient.mk (spoke i (γ b) bW) := by
        rw [←Path.Homotopic.Quotient.mk_trans]
        exact Path.Homotopic.Quotient.eq.mpr hl
      change (Path.Homotopic.Quotient.mk (r (γ a))).trans
        (Path.Homotopic.Quotient.mk (γ.subpath a b))=Path.Homotopic.Quotient.mk (r (γ b))
      rw [compares i (γ a) aW,compares i (γ b) bW,Path.Homotopic.Quotient.trans_assoc,hm]
    have small : uIcc s t⊆γ ⁻¹' W i := (actualFamilyShortSubintervalInBall ep ht).trans inside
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
    rw [Path.cast_trans _ _ rfl γ.source.symm γ.target.symm,actualFamilySpokeCast,sc]
  rw [pc',actualFamilySpokeCast] at H'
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

#print axioms a_true_open_cover_with_simply_connected_rooms_and_compatible_based_native_spokes_gives_actual_simple_connectedness
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
