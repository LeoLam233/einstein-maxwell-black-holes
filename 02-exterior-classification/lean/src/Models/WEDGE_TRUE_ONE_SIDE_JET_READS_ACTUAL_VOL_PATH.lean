import TOD2_WEDGE_ACTUAL_FIXED_BOX_WITH_COMPARISON_RADIUS_R4
import TOD2_WEDGE_TRUE_ARC_INTEGRAL_FROM_SAME_HESSIAN_R5
import TOD2_WEDGE_TRUE_ANCHORED_ARC_STAYS_PHYSICAL_BOX_R4
import TOD2_WEDGE_POSITIVE_ARC_UNIQUENESS_ON_TRUE_BOX_R5

/-! Tangent graph regularity near the edge after the inward
anchor is fixed: the candidate terminal jet equals the true
jet on the physical side, by the exact same Volterra path.
Only the actual positive segment is compared. -/
namespace EMClassification
open Set Filter Function GeodesicPath MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4830
set_option maxHeartbeats 4600000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))
local notation "V" => (X×X×J)

theorem norm_actual_wedge_terminal_candidate_reads_true_inside_first_jet
    (a:E→ℝ) (S:Set E) (cs:Convex ℝ S) (top C:ℝ)
    (lip:∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (p q:X) (hp:p.1∈S) (hq:q∈originalWedgeEpigraph a S top)
    (pTop:p.2<top) (inward:C*‖p.1-q.1‖<p.2-q.2)
    (f:X→ℝ) (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (Freg:ContDiff ℝ 2 F)
    (reg:∀x∈originalWedgeEpigraph a S top,DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (fderiv ℝ f) x)
    (hessian:∀x∈originalWedgeEpigraph a S top,
      fderiv ℝ (fderiv ℝ f) x=F (x,normOriginalWedgeFirstJet f x))
    (T K r:ℝ) (T0:0<T) (K0:0≤K) (small:T*K<1) (o:V)
    (L:∀x∈Metric.ball o r,∀y∈Metric.ball o r,
      ‖normWedgeAnchoredAutonomousHessian F x-normWedgeAnchoredAutonomousHessian F y‖≤K*‖x-y‖)
    (trueBall:∀t∈Icc (0:ℝ) T,normWedgeActualRescaledPath T p q f t∈Metric.ball o r)
    (Y:C(TimeBox T,V))
    (Yball:∀t:TimeBox T,Y t∈Metric.ball o r)
    (solution:
      let G := normWedgeAnchoredAutonomousHessian F
      let Gc := (norm_actual_wedge_anchored_autonomous_C2 F Freg).continuous
      let I := normWedgeAnchoredPhaseStart T (p,q,normOriginalWedgeFirstJet f p)
      Y=ContinuousMap.const _ I+pathPrimitiveCLM T T0.le (pathPostcompose G Gc Y)) :
    (Y ⟨T,⟨by linarith only [T0],le_rfl⟩⟩).2.2=normOriginalWedgeFirstJet f q := by
  let G := normWedgeAnchoredAutonomousHessian F
  let Gc := (norm_actual_wedge_anchored_autonomous_C2 F Freg).continuous
  let I := normWedgeAnchoredPhaseStart T (p,q,normOriginalWedgeFirstJet f p)
  obtain ⟨U,realRead,realLaw,term⟩ := norm_actual_wedge_true_anchored_arc_integral_equation
    a S cs top C lip p q hp hq pTop inward f F Freg reg hessian T T0
  have vLaw (t:TimeBox T) (_:0≤t.val) : Y t=I+pathPrimitiveCLM T T0.le (pathPostcompose G Gc Y) t :=
    congrArg (fun P:C(TimeBox T,V)=>P t) solution
  have orig (t:TimeBox T) (ht:t.val=0) :
      U t=I ∧ Y t=I := by
    have ez (g:C(TimeBox T,V)) : pathPrimitiveCLM T T0.le g t=0 := by
      change (∫s in (0:ℝ)..t.val,clampPath T T0.le g s)=0
      rw [ht,intervalIntegral.integral_same]
    constructor
    · rw [realLaw t (by rw [ht]),ez,add_zero]
    · rw [vLaw t (by rw [ht]),ez,add_zero]
  have paid (t:TimeBox T) (ht:0≤t.val) : ‖G (U t)-G (Y t)‖≤K*‖U t-Y t‖ := by
    exact L (U t) (realRead t ht ▸ trueBall t.val ⟨ht,t.property.2⟩) (Y t) (Yball t)
  have uni := norm_actual_wedge_positive_arc_uses_same_fixed_box_unique T K T0.le K0 small G Gc U Y I
    orig realLaw vLaw paid
  let t : TimeBox T := ⟨T,⟨by linarith only [T0],le_rfl⟩⟩
  change (Y t).2.2=_
  rw [←uni t T0.le]
  exact term

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_terminal_candidate_reads_true_inside_first_jet
