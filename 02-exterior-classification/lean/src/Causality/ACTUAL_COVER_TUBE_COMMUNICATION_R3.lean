import DOC_ACTUAL_PATHCLASS_CONNECTED
import CAUSAL_ACTUAL_COVER_STRICT_CHAIN_LIFT_R2
import CAUSAL_ACTUAL_COVER_PUSHUP
import CAUSAL_ACTUAL_COVER_STATIONARY_ORDER
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

/-- Real stationarity and actual path lifting: either end of an
ambient strict chain can be fixed over the original exterior. -/
theorem actualCover_lift_strict (x y : H.outside)
    (h : Chronological H.g H.timeDirection x.val y.val) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ActualStrictLiftPair H.g H.timeDirection H.outside (actualPathClassProjection x0) x.val y.val := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  exact actualStrictLiftChain H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R))
    (actualPathClassProjection x0) (actualPathCoverProjection_isCoveringMap x0) h x.property y.property

theorem actualCover_read_line (t : ℝ) (u : actualPathClassCover x0)
    (he : (actualPathClassProjection x0 u).val = H.flow.eval t x0.val) :
    ∃ i : {y : actualPathClassCover x0 // actualPathClassProjection x0 y = x0},
      H.actualCoverOrbitEval x0 t i.val = u := by
  let v := H.actualCoverOrbitEval x0 (-t) u
  have hv : actualPathClassProjection x0 v = x0 := by
    apply Subtype.ext
    change H.flow.eval (-t) (actualPathClassProjection x0 u).val = x0.val
    rw [he,←H.flow.add,neg_add_cancel,H.flow.zero]
  refine ⟨⟨v,hv⟩,?_⟩
  change H.actualCoverOrbitEval x0 t (H.actualCoverOrbitEval x0 (-t) u) = u
  rw [←H.actualCoverOrbitEval_add,add_neg_cancel,H.actualCoverOrbitEval_zero]

theorem actualCover_lifted_bracket (hx : x0.val ∈ endTail H.selectedEnd.ι H.R) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    let I := {y : actualPathClassCover x0 // p y = x0}
    let C := ActualCoverProjectedChronological H.g H.timeDirection H.outside p
    ∀ y, (∃ (i : I) (t : ℝ), C (H.actualCoverOrbitEval x0 t i.val) y) ∧
      (∃ (j : I) (s : ℝ), C y (H.actualCoverOrbitEval x0 s j.val)) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro y
  let p := actualPathClassProjection x0
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨a,b,h⟩ := H.actualFixedEndCompactBracket x hx {p y} isCompact_singleton
  obtain ⟨ha,hb⟩ := h (p y) (mem_singleton _)
  rw [hx'] at ha hb
  obtain ⟨u,hu,hu'⟩ :=
    (H.actualCover_lift_strict x0 (H.actualCoverOrbitClock x0 a) (p y) ha).2 y rfl
  obtain ⟨v,hv,hv'⟩ :=
    (H.actualCover_lift_strict x0 (p y) (H.actualCoverOrbitClock x0 b) hb).1 y rfl
  obtain ⟨i,hi⟩ := H.actualCover_read_line x0 a u hu
  obtain ⟨j,hj⟩ := H.actualCover_read_line x0 b v hv
  exact ⟨⟨i,a,hi.symm ▸ hu'⟩,⟨j,b,hj.symm ▸ hv'⟩⟩

/-- A nontrivial cover forces a strict connection between two
different lifts of one fixed far event after a positive translation. -/
theorem actualCover_nonsimple_strict (hx : x0.val ∈ endTail H.selectedEnd.ι H.R)
    (hns : ¬ SimplyConnectedSpace H.outside) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    let I := {y : actualPathClassCover x0 // p y = x0}
    let C := ActualCoverProjectedChronological H.g H.timeDirection H.outside p
    ∃ i j : I, i ≠ j ∧ ∃ t : ℝ, 0 < t ∧ C i.val (H.actualCoverOrbitEval x0 t j.val) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  let _ : PathConnectedSpace (actualPathClassCover x0) := actualPathClass_pathConnected x0
  let p := actualPathClassProjection x0
  let I := {y : actualPathClassCover x0 // p y = x0}
  let C := ActualCoverProjectedChronological H.g H.timeDirection H.outside p
  let F := H.actualCoverOrbitEval x0
  let γ := fun (i : I) (t : ℝ) => F t i.val
  by_contra hbad
  apply hns
  apply actualPathClass_baseFiber_subsingleton_implies_simplyConnected x0
  apply actualCover_line_communication C (H.actualCover_chronological_open x0)
    (fun _ _ _ u v => Relation.TransGen.trans u v) γ (H.actualCover_lifted_bracket x0 hx)
  intro i j a b hij
  by_contra hne
  change C (H.actualCoverOrbitEval x0 a i.val) (H.actualCoverOrbitEval x0 b j.val) at hij
  have h := H.actualCover_stationary_strict x0 (-a) hij
  rw [←H.actualCoverOrbitEval_add,neg_add_cancel,H.actualCoverOrbitEval_zero,
    ←H.actualCoverOrbitEval_add] at h
  have hbase := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside p h
  change Chronological H.g H.timeDirection (p i.val).val (H.flow.eval (-a+b) (p j.val).val) at hbase
  obtain ⟨x,hx,hx'⟩ := hx
  rw [i.property,j.property,←hx'] at hbase
  let z : H.FarLabel := ⟨x,hx⟩
  exact hbad ⟨i,j,hne,-a+b,H.actualOriginalFarArrival_positive z z _ hbase,h⟩

end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) {R : ℝ}

/-- Concrete contact data extracted below from the failure of simple
connectivity. Both surfaces are genuine lifts, parametrized on the
whole unit sphere. All pairs of endpoints are competitors. -/
structure ActualFirstConnector (hR : H.R < R) where
  first : ActualEndUnitSphere → actualPathClassCover x0
  last : ActualEndUnitSphere → actualPathClassCover x0
  first_cont : @Continuous ActualEndUnitSphere (actualPathClassCover x0) inferInstance
    (actualPathCoverTopology x0) first
  last_cont : @Continuous ActualEndUnitSphere (actualPathClassCover x0) inferInstance
    (actualPathCoverTopology x0) last
  first_proj : actualPathClassProjection x0 ∘ first = H.actualSphereChart hR
  last_proj : actualPathClassProjection x0 ∘ last = H.actualSphereChart hR
  disjoint : Disjoint (range first) (range last)
  initial : ActualEndUnitSphere
  final : ActualEndUnitSphere
  time : ℝ
  pos : 0 < time
  least : IsLeast (H.actualCover_arrivals x0 (range first) (range last)) time
  link :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
      (first initial) (H.actualCoverOrbitEval x0 time (last final))
  achronal :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ u v, ¬ ActualCoverProjectedChronological H.g H.timeDirection H.outside
      (actualPathClassProjection x0) (first u) (H.actualCoverOrbitEval x0 time (last v))

/-- Given a failure of simple connectivity, this construction works
at every prescribed far radius, hence also beyond any radius later
required by the expansion estimates. -/
theorem actualFirstConnector_exists (hR : H.R < R) (pole : ActualEndUnitSphere)
    (hns : ¬ SimplyConnectedSpace H.outside) :
    Nonempty (H.ActualFirstConnector (H.actualSphereChart hR pole) hR) := by
  let z := H.actualSphereChart hR pole
  let _ : TopologicalSpace (actualPathClassCover z) := actualPathCoverTopology z
  let p := actualPathClassProjection z
  have hx : z.val ∈ endTail H.selectedEnd.ι H.R :=
    ⟨R • pole.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR pole).symm,
      (H.actualSphereChart_val hR pole).symm⟩
  obtain ⟨i,j,hne,t,ht,hij⟩ := H.actualCover_nonsimple_strict z hx hns
  obtain ⟨L,hL,hsep,_⟩ := H.actualSphere_lifts z hR pole
  let A := range (L i)
  let B := range (L j)
  have hS : ∀ u ∈ A ∪ B, (p u).val ∈ H.selectedEnd.ι '' {x : SpaceModel | ‖x‖ = R} := by
    have he (k) (a : ActualEndUnitSphere) : p (L k a) ∈ range (H.actualSphereChart hR) :=
      ⟨a,(congrFun (hL k).2.1 a).symm⟩
    intro u hu
    have hd : p u ∈ range (H.actualSphereChart hR) := by
      rcases hu with ⟨a,rfl⟩|⟨a,rfl⟩
      · exact he i a
      · exact he j a
    rw [H.actualSphereChart_range hR] at hd
    exact hd
  let F := H.actualCover_arrivals z A B
  have hF : F.Nonempty :=
    ⟨t,ht.le,i.val,⟨pole,(hL i).2.2.1⟩,j.val,⟨pole,(hL j).2.2.1⟩,
      actualCoverProjectedChronological_toReach H.g H.timeDirection H.outside p hij⟩
  obtain ⟨hl,hpos,hach⟩ := H.actualCover_first_arrival z hR A B (hL i).2.2.2
    (hL j).2.2.2 (hsep hne) hS hF
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,hab⟩ := hl.1.2
  exact ⟨⟨L i,L j,(hL i).1,(hL j).1,(hL i).2.1,(hL j).2.1,hsep hne,
    a,b,sInf F,hpos,hl,hab,fun u v => hach _ (mem_range_self u) _ (mem_range_self v)⟩⟩

end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

/-- A weak link between translated copies of the acausal cut must
increase the translation parameter, unless it is the identical
lifted endpoint. No weak-to-strict upgrade is assumed. -/
theorem actualCover_cut_time {u v : actualPathClassCover x0}
    (hu : actualPathClassProjection x0 u ∈ H.cutInExterior)
    (hv : actualPathClassProjection x0 v ∈ H.cutInExterior)
    (ht : (actualPathClassProjection x0 v).val ∈ endTail H.selectedEnd.ι H.R)
    (t s : ℝ) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
      (H.actualCoverOrbitEval x0 t u) (H.actualCoverOrbitEval x0 s v) →
      t < s ∨ (t = s ∧ u = v) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : T2Space M := H.hausdorff
  dsimp only
  intro h
  have hj := H.actualCover_stationary_reach x0 (-t) h
  rw [← H.actualCoverOrbitEval_add,neg_add_cancel,H.actualCoverOrbitEval_zero,
      ← H.actualCoverOrbitEval_add] at hj
  rcases lt_trichotomy t s with hts|hts|hts
  · exact Or.inl hts
  · subst s
    rw [neg_add_cancel,H.actualCoverOrbitEval_zero] at hj
    exact Or.inr ⟨rfl,actualCoverProjectedReach_eq_of_cut_membership H.g H.timeDirection
      H.outside (range H.cut.inclusion) H.globally_hyperbolic.1 H.cut.acausal
      (actualPathClassProjection x0) hu hv hj⟩
  · have hc := H.actualCover_line_strict x0 v ht (a:=-t+s) (b:=0) (by linarith)
    rw [H.actualCoverOrbitEval_zero] at hc
    have hab := (H.actualCover_pushup x0 hj).2 v hc
    exact False.elim ((H.actualCut_noChronology hu hv)
      (actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
        (actualPathClassProjection x0) hab))

end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualFirstConnector

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {R : ℝ} {hR : H.R < R} (E : H.ActualFirstConnector x0 hR)

noncomputable def start := E.first E.initial
noncomputable def finish := H.actualCoverOrbitEval x0 E.time (E.last E.final)

theorem first_point (u : ActualEndUnitSphere) :
    actualPathClassProjection x0 (E.first u) ∈ H.cutInExterior ∧
    (actualPathClassProjection x0 (E.first u)).val ∈ endTail H.selectedEnd.ι H.R := by
  have h : actualPathClassProjection x0 (E.first u) = H.actualSphereChart hR u :=
    congrFun E.first_proj u
  rw [h]
  exact ⟨(H.actualTailCut ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm⟩).property,
    ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm,(H.actualSphereChart_val hR u).symm⟩⟩

theorem last_point (u : ActualEndUnitSphere) :
    actualPathClassProjection x0 (E.last u) ∈ H.cutInExterior ∧
    (actualPathClassProjection x0 (E.last u)).val ∈ endTail H.selectedEnd.ι H.R := by
  have h : actualPathClassProjection x0 (E.last u) = H.actualSphereChart hR u :=
    congrFun E.last_proj u
  rw [h]
  exact ⟨(H.actualTailCut ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm⟩).property,
    ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm,(H.actualSphereChart_val hR u).symm⟩⟩

theorem distinct : E.start ≠ E.finish := by
  intro he
  have hj := H.actualCover_cut_time x0 (E.last_point E.final).1 (E.first_point E.initial).1
    (E.first_point E.initial).2 E.time 0
  dsimp only at hj
  rw [H.actualCoverOrbitEval_zero] at hj
  have hr : H.actualCoverOrbitEval x0 E.time (E.last E.final) = E.first E.initial := he.symm
  rw [hr] at hj
  rcases hj Relation.ReflTransGen.refl with h|h
  · exact (not_lt_of_ge E.pos.le) h
  · exact E.pos.ne' h.1

/-- A connector cannot return even to another point of its starting
tube. This compares with the stationary line through the *new*
point and uses free variation over the entire first sphere. -/
theorem first_tube (t : ℝ) (u : ActualEndUnitSphere) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let J := ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
    let y := H.actualCoverOrbitEval x0 t (E.first u)
    J E.start y → J y E.finish → t = 0 ∧ y = E.start := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro hj hk
  have ht := H.actualCover_cut_time x0 (E.first_point E.initial).1 (E.first_point u).1
    (E.first_point u).2 0 t
  dsimp only at ht
  rw [H.actualCoverOrbitEval_zero] at ht
  rcases ht hj with h|⟨h,he⟩
  · have hc := H.actualCover_line_strict x0 (E.first u) (E.first_point u).2 h
    rw [H.actualCoverOrbitEval_zero] at hc
    exact False.elim (E.achronal u E.final ((H.actualCover_pushup x0 hk).1 _ hc))
  · subst t
    exact ⟨rfl,(H.actualCoverOrbitEval_zero x0 (E.first u)).trans he.symm⟩

theorem last_tube (t : ℝ) (u : ActualEndUnitSphere) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let J := ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
    let y := H.actualCoverOrbitEval x0 t (E.last u)
    J E.start y → J y E.finish → t = E.time ∧ y = E.finish := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro hj hk
  have ht := H.actualCover_cut_time x0 (E.last_point u).1 (E.last_point E.final).1
    (E.last_point E.final).2 t E.time
  rcases ht hk with h|⟨h,he⟩
  · have hc := H.actualCover_line_strict x0 (E.last u) (E.last_point u).2 h
    exact False.elim (E.achronal E.initial u ((H.actualCover_pushup x0 hj).2 _ hc))
  · subst t
    exact ⟨rfl,congrArg (H.actualCoverOrbitEval x0 E.time) he⟩

theorem no_strict_link :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let J := ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
    let C := ActualCoverProjectedChronological H.g H.timeDirection H.outside (actualPathClassProjection x0)
    ∀ ⦃x y⦄, J E.start x → J y E.finish → ¬ C x y := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro x y hax hyb h
  exact E.achronal E.initial E.final
    ((H.actualCover_pushup x0 hax).2 _ ((H.actualCover_pushup x0 hyb).1 _ h))

end ClassificationInput.ActualFirstConnector
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_lift_strict
#print axioms EMClassification.ClassificationInput.actualCover_read_line
#print axioms EMClassification.ClassificationInput.actualCover_lifted_bracket
#print axioms EMClassification.ClassificationInput.actualCover_nonsimple_strict
#print axioms EMClassification.ClassificationInput.actualFirstConnector_exists
#print axioms EMClassification.ClassificationInput.actualCover_cut_time
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.first_point
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.last_point
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.distinct
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.first_tube
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.last_tube
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.no_strict_link
