import TOD4_TOD5_S1_ACTUAL_SAME_LIFTED_WIDER_PIECE_HAS_ROBUST_TERMINAL_REACH_IN_ITS_OWN_SOURCE_BOX_R3
import TOD4_TOD5_S1_ACTUAL_APPEND_PHYSICAL_UNIT_LEG_RETAINS_BOTH_ARCS_EXACTLY_FOR_SOURCE_LIFTS_R3
import TOD4_S1_ACTUAL_APPEND_UNIT_LEG_TO_SAME_PHYSICAL_WORD_R2

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

inductive ActualS1LiftedNativeWiderPath
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (π : X→M) (U : Set X) (a : X) : X→ℝ→Prop
| constant (aU : a∈U) : ActualS1LiftedNativeWiderPath H V ε π U a a 0
| append {d : ℝ} (P : ActualS1LiftedNativeWiderPiece H V ε π U)
    (prev : ActualS1LiftedNativeWiderPath H V ε π U a (P.event 0) d) :
    ActualS1LiftedNativeWiderPath H V ε π U a (P.event 1) (d+P.length)

namespace ActualS1LiftedNativeWiderPath
variable {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x}
  {ε : ℝ} {π : X→M} {U : Set X}

theorem trans {a b c : X} {u v : ℝ}
    (A : ActualS1LiftedNativeWiderPath H V ε π U a b u)
    (B : ActualS1LiftedNativeWiderPath H V ε π U b c v) :
    ActualS1LiftedNativeWiderPath H V ε π U a c (u+v) := by
  induction B with
  | constant _ => simpa only [add_zero] using A
  | append P _ IH => rw [←add_assoc]; exact .append P IH

set_option maxHeartbeats 2800000 in
/-- An actual finite concatenation in the separated source
has one physical unit word and its own global continuous
source path, with the same duration and same source endpoints.
This is stronger than only matching the projected endpoints. -/
theorem actualS1_same_lifted_native_path_registers_exact_physical_word_and_source
    (K : Set M) (PK : MapsTo π U K) {a b : X} {d : ℝ}
    (A : ActualS1LiftedNativeWiderPath H V ε π U a b d) :
    ∃ (W : ActualS1WidenedFiniteUnitWord H V ε K) (c : ℝ→X),
      W.t W.n=d ∧ Continuous c ∧ c 0=a ∧ c (W.t W.n)=b ∧
      MapsTo c (Icc (0:ℝ) (W.t W.n)) U ∧ EqOn (π∘c) W.curve (Icc (0:ℝ) (W.t W.n)) := by
  classical
  induction A with
  | constant aU =>
      exact ⟨actualS1_constantNativeUnitWord ε K (π a) (PK aU),fun _=>a,rfl,
        continuous_const,rfl,rfl,(fun _ _=>aU),fun _ _=>rfl⟩
  | @append d P prev IH =>
      obtain ⟨W,b,L,bc,b0,b1,bU,w⟩ := IH
      obtain ⟨g,k,p0,kc,k0,k1,kU,kg,leg⟩ :=
        P.actualS1_lifted_native_piece_supplies_its_own_continuous_source_with_the_exact_unit_leg
      let l := W.t W.n
      have l0 : 0≤l := by
        change 0≤W.t W.n
        rw [←W.t0]
        exact W.mono (Nat.zero_le _)
      have kap : P.box.target⊆K := by
        intro y Y
        let x := P.box.symm y
        have X : x∈P.box.source := P.box.map_target Y
        have R : π x=y := (P.read X).trans (P.box.right_inv Y)
        exact R ▸ PK (P.sub X)
      have newLeg : ActualS1NativeUnitLegProperty H V ε K g P.length :=
        fun t T=>⟨kap (leg t T).1,(leg t T).2⟩
      have mid : b l=k 0 := b1.trans k0.symm
      have gm : W.curve l=g 0 := (w (show l∈Icc (0:ℝ) l from ⟨l0,le_rfl⟩)).symm.trans
        ((congrArg π mid).trans (kg (show (0:ℝ)∈Icc (0:ℝ) P.length from ⟨le_rfl,p0⟩)))
      obtain ⟨Z,ZL,Z0,Z1,ZC⟩ := W.actualS1_append_preserving_both_exact_physical_legs g P.length p0 newLeg gm
      let β := fun t=>if t≤l then b t else k (t-l)
      have prevR (t : ℝ) (T : t≤l) : β t=b t := ite_eq_left T
      have nextR (t : ℝ) (T : l≤t) : β t=k (t-l) := by
        rcases lt_or_eq_of_le T with h|h
        · exact ite_eq_right h.not_ge
        · subst t
          rw [prevR l le_rfl,sub_self]
          exact mid
      have dom (t : ℝ) (T : t∈Icc l (l+P.length)) : t-l∈Icc (0:ℝ) P.length :=
        ⟨sub_nonneg.mpr T.1,sub_le_iff_le_add.mpr (T.2.trans_eq (add_comm l P.length))⟩
      have ZL' : Z.t Z.n=l+P.length := ZL
      refine ⟨Z,β,ZL.trans (congrArg (fun x=>x+P.length) L),
        actualS1_continuous_join_of_same_two_source_legs l b k bc kc mid,(prevR 0 l0).trans b0,?_,?_,?_⟩
      · rw [ZL',nextR (l+P.length) (le_add_of_nonneg_right p0),add_sub_cancel_left]
        exact k1
      · intro t T
        by_cases E : t≤l
        · rw [prevR t E]
          exact bU ⟨T.1,E⟩
        · rw [nextR t (le_of_not_ge E)]
          exact kU (dom t ⟨le_of_not_ge E,by simpa only [ZL'] using T.2⟩)
      · intro t T
        change π (β t)=Z.curve t
        rw [ZC]
        change π (β t) = (if t≤l then W.curve t else g (t-l))
        by_cases E : t≤l
        · rw [prevR t E,ite_eq_left E]
          exact w ⟨T.1,E⟩
        · rw [nextR t (le_of_not_ge E),ite_eq_right E]
          exact kg (dom t ⟨le_of_not_ge E,by simpa only [ZL'] using T.2⟩)

theorem actualS1_true_lifted_wider_path_has_robust_terminal_in_same_source
    {a b : X} {d : ℝ} (A : ActualS1LiftedNativeWiderPath H V ε π U a b d)
    (N : a≠b∨d≠0) (KT : ∀ x∈U,H.g (π x) (V (π x)) (V (π x))<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (u : ℝ) (h : u<d) :
    ∀ᶠ y in 𝓝 b,∃ v,ActualS1LiftedNativeWiderPath H V ε π U a y v ∧ u<v := by
  cases A with
  | constant _ => exact (N.elim (fun E=>E rfl) (fun E=>E rfl)).elim
  | @append d P prev =>
    let η := (d+P.length-u)/2
    have η0 : 0<η := half_pos (sub_pos.mpr h)
    filter_upwards [P.actualS1_same_lifted_piece_can_perturb_its_terminal_event_in_its_own_source_box
      KT VS η η0] with y Y
    obtain ⟨Q,_,R,E,W⟩ := Y
    have prev' : ActualS1LiftedNativeWiderPath H V ε π U a (Q.event 0) d := by rwa [R]
    refine ⟨d+Q.length,?_,?_⟩
    · rw [←E]
      exact .append Q prev'
    · have J := (abs_lt.mp W).1
      dsimp only [η] at J η0
      linarith only [J,η0]

end ActualS1LiftedNativeWiderPath
end
end EMClassification
#print axioms EMClassification.ActualS1LiftedNativeWiderPath.trans
#print axioms EMClassification.ActualS1LiftedNativeWiderPath.actualS1_same_lifted_native_path_registers_exact_physical_word_and_source
#print axioms EMClassification.ActualS1LiftedNativeWiderPath.actualS1_true_lifted_wider_path_has_robust_terminal_in_same_source
