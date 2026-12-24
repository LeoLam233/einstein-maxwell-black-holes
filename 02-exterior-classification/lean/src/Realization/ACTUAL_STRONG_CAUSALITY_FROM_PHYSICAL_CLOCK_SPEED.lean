import INPUT_FOUNDATION
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! A genuine time-speed inequality for the original pieces gives the
strong-causality neighborhoods of the original exterior. Use the
intersection of the two open oriented cones with the same clock,
so causal convexity follows exactly, not by an approximate ball. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M]

theorem actual_causal_finite_word_speed_from_true_pieces
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M) (T:D→ℝ) (K:ℝ)
    (H:∀x y:D,CausalPieceIn g V D x y→dist x y≤K*(T y-T x)) :
    ∀x y:D,CausalIn g V D x y→dist x y≤K*(T y-T x) := by
  intro x y J
  induction J with
  | refl => simp
  | @tail y z _ R ih =>
      calc
        dist x z≤dist x y+dist y z := dist_triangle _ _ _
        _≤K*(T y-T x)+K*(T z-T y) := add_le_add ih (H y z R)
        _=K*(T z-T x) := by ring

theorem actual_strong_causality_from_same_physical_clock_speed
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M)
    (clock:D→ℝ) (C:Continuous clock) (K:ℝ)
    (H:∀x y:D,CausalPieceIn g V D x y→dist x y≤K*(clock y-clock x)) :
    StronglyCausalOn g V D := by
  intro p U o P
  obtain ⟨ε,ε0,L⟩ := Metric.isOpen_iff.mp o p P
  let F:=fun q:D=>dist q p+K*(clock q-clock p)
  let G:=fun q:D=>dist q p+K*(clock p-clock q)
  let N:=F ⁻¹' Iio ε ∩ G ⁻¹' Iio ε
  have F0 : Continuous F := (continuous_id.dist continuous_const).add
    (continuous_const.mul (C.sub continuous_const))
  have G0 : Continuous G := (continuous_id.dist continuous_const).add
    (continuous_const.mul (continuous_const.sub C))
  have op : IsOpen N := (isOpen_Iio.preimage F0).inter (isOpen_Iio.preimage G0)
  have cp : p∈N := by
    change F p<ε ∧ G p<ε
    simpa only [F,G,dist_self,sub_self,mul_zero,add_zero] using And.intro ε0 ε0
  have sub : N⊆U := by
    intro q Q
    apply L
    apply Metric.mem_ball.mpr
    have E : F q<ε ∧ G q<ε := Q
    unfold F G at E
    linarith only [E.1,E.2]
  refine ⟨N,op,cp,sub,?_⟩
  intro x X y Y z hx hy
  have zx := actual_causal_finite_word_speed_from_true_pieces g V D clock K H x z hx
  have zy := actual_causal_finite_word_speed_from_true_pieces g V D clock K H z y hy
  have DX : dist z p≤dist x z+dist x p := by
    rw [dist_comm x z]
    exact dist_triangle _ _ _
  have DY : dist z p≤dist z y+dist y p := dist_triangle _ _ _
  have f : F z≤F y := by unfold F;linarith only [zy,DY]
  have g : G z≤G x := by unfold G;linarith only [zx,DX]
  exact ⟨f.trans_lt Y.1,g.trans_lt X.2⟩

end
end EMClassification
#print axioms EMClassification.actual_causal_finite_word_speed_from_true_pieces
#print axioms EMClassification.actual_strong_causality_from_same_physical_clock_speed
