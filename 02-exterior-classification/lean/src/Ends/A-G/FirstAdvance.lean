import C30RSeatEndsInvariantClock
import C30RSeatEndsAffineLift
import C30RSeatEndsPeriodicFrame
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A positive angular period on a compact sign-pure subregion strictly advances
the physical affine parameter already after ONE period, not just a large power.
This includes in particular missing-corner angles, with no presupposed origin,
nondegenerate model, or affine gain. -/
theorem even_the_first_angular_return_strictly_advances_the_true_affine_generator_on_a_compact_invariant_ordinary_set
    {Y:Type*}(H:ClassificationInput (M:=M) (S:=S))(up:Bool)(k:Y→M×SpaceTimeModel)
    (P:ℝ→Y→Y)(b:ℝ→Y→ℝ×ℝ)(zero:∀y,P 0 y=y)(group:∀s t y,P (s+t) y=P s (P t y))
    (paid:∀s y,let z:=H.stationaryPhase s (k (P (-s) y));ActualAffineRead H (k y) z (b s y) ∧ (∀e,ActualAffineRead H (k y) z e→e=b s y))
    (b0:∀y,b 0 y=(0,1))(A:ℝ)(Apos:0<A)(order:∀s t:ℝ,A≤(if up then t-s else s-t)→∀y:Y,(b s y).1<(b t y).1)
    (x:Y)(T:ℝ)(tp:0<T)(ret:P T x=x):
    let s:=orientedStationaryTime up T
    0<(b s x).1 ∧ StrictMono (readLift (b s x)) ∧
      BijOn (readLift (b s x)) (H.originalCenteredAffineDomain (k x)) (H.originalCenteredAffineDomain (k x)) ∧
      (∀r∈H.originalCenteredAffineDomain (k x),H.originalCenteredAffinePhase (k x) (readLift (b s x) r)=phaseScale (b s x).2 (H.stationaryPhase s (H.originalCenteredAffinePhase (k x) r))) ∧
      ∀n:ℕ,(b ((n:ℝ)*s) x).1=(readLift (b s x))^[n] 0 :=by
  intro s
  have nret:P (-T) x=x:=by
    calc P (-T) x=P (-T) (P T x):=by rw [ret]
         _=x:=by rw [←group,neg_add_cancel,zero]
  have sx:P s x=x:=by change P (if up then T else -T) x=x;split <;> assumption
  have sx':P (-s) x=x:=by calc
    P (-s) x=P (-s) (P s x):=by rw [sx]
    _=x:=by rw [←group,neg_add_cancel,zero]
  have root:ActualAffineRead H (k x) (H.stationaryPhase s (k x)) (b s x):=by simpa only [sx'] using (paid s x).1
  obtain ⟨mono,dom,physical⟩:=genuine_affine_translation_of_the_original_maximal_parameter_domain H (k x) (k x) s (b s x) root
  have coc:=genuine_stationary_read_cocycle H k P b zero group paid
  let lift:=readLift (b s x)
  have arr(n:ℕ):(b ((n:ℝ)*s) x).1=lift^[n] 0:=by
    induction n with
    | zero => simp [b0]
    | succ n ih =>
      have step:=congrArg Prod.fst (coc s ((n:ℝ)*s) x)
      rw [sx] at step
      change (b (s+(n:ℝ)*s) x).1=lift (b ((n:ℝ)*s) x).1 at step
      simpa only [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*s) s,Function.iterate_succ_apply',ih] using step
  have drift:0<(b s x).1:=by
    by_contra! h
    have push:lift 0≤0:=by simpa only [lift,readLift,zero_div,zero_add] using h
    have none(n:ℕ):lift^[n] 0≤0:=by
      induction n with
      | zero=>exact le_rfl
      | succ n ih=>rw [Function.iterate_succ_apply'];exact (mono.monotone ih).trans push
    obtain ⟨n,high⟩:=exists_nat_gt (A/T)
    have step:A<(n:ℝ)*T:=(div_lt_iff₀ tp).mp high
    have large:A≤(if up then (n:ℝ)*s-0 else 0-(n:ℝ)*s):=by
      cases up <;> simpa only [s,orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true,zero_sub,sub_zero,mul_neg,neg_neg] using step.le
    have later:=order 0 ((n:ℝ)*s) large x
    rw [b0,arr] at later
    exact (not_lt_of_ge (none n)) later
  exact ⟨drift,mono,dom,physical,arr⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.even_the_first_angular_return_strictly_advances_the_true_affine_generator_on_a_compact_invariant_ordinary_set
