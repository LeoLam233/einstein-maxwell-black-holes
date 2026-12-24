import C30RTod5TheSamePositiveGravityLogarithmRebasesToItsActualRindlerRadiusAndZeroTimeAngleWithoutMovingAnyEndCut
import C30RTod5TheSameCountedPhysicalEndWriterCoversEveryEventOfItsOwnStationarySaturatedDeepLogRoomR3

namespace EMClassification.Tod4
open Set Filter Function C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The positive Gaussian logarithm has one ordinary Rindler
description with its material angle read at the *actual* time-zero
event, not at the original Gaussian's fixed material time. -/
theorem c30rTod5_the_original_ordinary_positive_gravity_cut_is_written_at_literal_zero_clock_and_its_true_rindler_radius_on_the_same_orbit
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
    (J:ℝ→ℝ×↥c.val→M)
    (base:∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,
      ∃h:J z.1.val (0,z.2)∈H.outside,D.b z=H.actualOrbitProjection ⟨J z.1.val (0,z.2),h⟩)
    (up:Bool)(ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
      J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
    (e k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (l κ:ℝ)(kp:0<κ)
    (eread:∀a,a>l→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y))
    (read:∀b y,k.symm (b,y)=e.symm (2*b-Real.log (κ/2),D.P.eval ((2*b-Real.log (κ/2))/(2*κ)) y))
    (τ:M→ℝ)(w:ℝ)(wp:0<w)
    (tread:∀r∈Ioo (0:ℝ) w,∀s y,τ (J r (s,y))=orientedStationaryTime up (s-(2*κ)⁻¹*Real.log r)) :
    ∃ B>(l+Real.log (κ/2))/2,∀b>B,∀y:↥c.val,
      let r:=(κ/2)*(Real.exp (-b))^2
      let t:= -((2*b-Real.log (κ/2))/(2*κ))
      let p:=J r (t,y)
      ∃ hp:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,hp⟩ ∧
        τ p=0 ∧ Real.sqrt (2*r/κ)=Real.exp (-b) := by
  classical
  let a:=Real.log (κ/2)
  let A:=max (max l (-Real.log ε)) (-Real.log w)
  let B:=(A+a)/2+1
  have lA:l≤A:=(le_max_left _ _).trans (le_max_left _ _)
  have epA:-Real.log ε≤A:=(le_max_right _ _).trans (le_max_left _ _)
  have wpA:-Real.log w≤A:=le_max_right _ _
  have lB:(l+a)/2<B:=by
    dsimp only [B]
    linarith only [lA]
  refine ⟨B,lB,?_⟩
  intro b bl y r t p
  let s:=2*b-a
  have hs:A<s:=by dsimp only [B] at bl;dsimp only [s];linarith only [bl]
  obtain ⟨v,vr,vo⟩:=eread s (lA.trans_lt hs) (D.P.eval (-t) y)
  have val:Real.exp (-s)=r:=
    (c30rTod5_the_actual_positive_gravity_cap_radius_and_its_zero_time_lie_on_the_same_raw_gaussian_radius κ b kp).1
  have rp:0<r:=val ▸ Real.exp_pos _
  have rsmall:r<ε:=by
    rw [←val,←Real.exp_log ep]
    apply Real.exp_lt_exp.mpr
    linarith only [hs,epA]
  have rw':r<w:=by
    rw [←val,←Real.exp_log wp]
    apply Real.exp_lt_exp.mpr
    linarith only [hs,wpA]
  have ve:v.val=r:=vr.trans val
  obtain ⟨h0,base0⟩:=base (v,D.P.eval (-t) y)
  let p₀:H.actualOutsideOpen:=⟨J v.val (0,D.P.eval (-t) y),h0⟩
  have fl:=flight r ⟨rp,rsmall⟩ (0,D.P.eval (-t) y) t
  have undo:D.P.eval t (D.P.eval (-t) y)=y:=by rw [←D.P.add,add_neg_cancel,D.P.zero]
  dsimp only [Prod.fst,Prod.snd] at fl
  rw [zero_add,undo,←ve] at fl
  have flow:H.flow.eval (orientedStationaryTime up t) p₀.val=p:=by
    change H.flow.eval (orientedStationaryTime up t) (J v.val (0,D.P.eval (-t) y))=J r (t,y)
    exact fl.symm.trans (congrArg (fun t₀:ℝ=>J t₀ (t,y)) ve)
  have into:p∈H.outside:=flow ▸ H.outside_stationary _ p₀.property
  let p₁:H.actualOutsideOpen:=⟨p,into⟩
  have rel:H.actualOrbitProjection p₀=H.actualOrbitProjection p₁:=
    Quotient.sound (show (orbitSetoid H.flow H.outside).r p₀ p₁ from ⟨orientedStationaryTime up t,flow⟩)
  have unneg:-t=s/(2*κ):=neg_neg _
  have oname:k.symm (b,y)=D.b (v,D.P.eval (-t) y):=by
    have eq:=read b y
    change k.symm (b,y)=e.symm (s,D.P.eval (s/(2*κ)) y) at eq
    rw [←unneg] at eq
    exact eq.trans vo
  have kin:=c30rTod5_the_actual_positive_gravity_cap_radius_and_its_zero_time_lie_on_the_same_raw_gaussian_radius κ b kp
  have zero:t-(2*κ)⁻¹*Real.log r=0:=by
    rw [←val]
    exact kin.2.2
  have readz:τ p=0:=by
    rw [show p=J r (t,y) from rfl,tread r ⟨rp,rw'⟩,zero]
    cases up <;>simp [orientedStationaryTime]
  exact ⟨into,oname.trans (base0.trans rel),readz,by rw [←val];exact kin.2.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_ordinary_positive_gravity_cut_is_written_at_literal_zero_clock_and_its_true_rindler_radius_on_the_same_orbit
