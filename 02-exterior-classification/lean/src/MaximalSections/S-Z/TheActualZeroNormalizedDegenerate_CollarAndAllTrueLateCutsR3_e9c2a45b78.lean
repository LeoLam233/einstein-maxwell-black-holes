import C30RTod5EveryLateDensityCorotatingCutHasItsLiteralOriginalInverseAndTheSameTrueClosedDeepTailR5
import C30RTod5TheActualZeroModelTimeCorotatingAngleRebasesTheOldCountedLabelByExactlyTheOriginalStationaryReturnR2
import C30RSeatEndsTheActuallyCountedDegenerateMaterialProductOwnsItsSameDensityRadiusAndExactInverseRadiusClockOnEveryOriginalOrbitWithAllCorotatingAngleTimesR2

namespace EMClassification.Tod4
open C30RSeatEnds ClassificationInput WedgeEdge Set Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "D₄" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D₄ M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The new logarithmic orbit chart is the chart of the actual zero
of the normalized model clock. At depth b and angle θ the represented
event is J(Γθ e^{-b},−e^b,Φ_W(b)θ), not the old material zero-time
event. The real stationary flow identifies exactly those two events
in Q, and the physical re-timing leaves every depth cut unchanged. -/
theorem c30rTod5_the_same_counted_degenerate_end_owns_its_real_clock_zero_corotating_orbit_chart_and_every_late_closed_truncation
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (t:ℝ)(et:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
    (closed:∀s> -Real.log t,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
    (read:∀s,-Real.log t<s→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),v.val=Real.exp (-s) ∧ e.symm (s,y)=D.b (v,y))
    (Γ:↥c.val→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)
    (W:ℝ→↥c.val→↥c.val)(wc:Continuous (fun z:ℝ×↥c.val=>W z.1 z.2))
    (W₀:∀y,W 0 y=y)(Wa:∀s t y,W (s+t) y=W s (W t y))(Wi:∀s y,Γ (W s y)=Γ y)
    (pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))(Pi:∀s y,Γ (D.P.eval s y)=Γ y)
    (J:ℝ→ℝ×↥c.val→M)(base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,
      ∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)
    (up:Bool)(ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
      J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w)):
    ∃ B≥0,(∀y, |Real.log (Γ y)|≤B) ∧ ∃ (L:ℝ) (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val)),
      -Real.log t+B<L ∧ k.target=Ioi L×ˢ(univ:Set ↥c.val) ∧ k.source⊆e.source ∧
      (∀b y,k.symm (b,y)=e.symm (b-Real.log (Γ y),D.P.eval (Real.exp b) (W b y))) ∧
      (∀b>L,∀y:↥c.val,
        let p:=J (Γ y*Real.exp (-b)) (-Real.exp b,W b y)
        ∃ h:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,h⟩) ∧
      ∀s>L,IsClosed (k.symm '' (Ici s×ˢ(univ:Set ↥c.val))) ∧ IsOpen (k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))) ∧
        e.symm '' (Ioi (s+B)×ˢ(univ:Set ↥c.val)) ⊆ k.symm '' (Ioi s×ˢ(univ:Set ↥c.val)) ∧
        k.symm '' (Ioi s×ˢ(univ:Set ↥c.val)) ⊆ e.symm '' (Ioi (s-B)×ˢ(univ:Set ↥c.val)) := by
  classical
  obtain ⟨x,xc⟩:=c.property
  have comp:IsCompact c.val:=by
    rw [←xc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 x).2.1
  letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp comp
  obtain ⟨B,Bp,bd,collar⟩:=c30rTod5_the_same_true_degenerate_orbit_collar_owns_its_cofinal_density_depth_and_its_original_closed_deep_tails
    e (-Real.log t) et closed Γ gc gp W wc W₀ Wa Wi
  let L:=max (-Real.log t+B+1) (-Real.log ε+B+1)
  have Lt:-Real.log t+B<L:= (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have Le:-Real.log ε+B<L:= (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  obtain ⟨k,kt,ks,ki,kf,kclosed,co⟩:=collar L Lt
  obtain ⟨φ,φs,φt,φcut,φread⟩:=
    c30rTod5_the_new_zero_model_clock_reads_the_exact_old_stationary_orbit_phase_inside_its_same_corotating_angular_label
      e k L kt Γ W wc W₀ Wa D.P.eval pc D.P.zero D.P.add Wi Pi ki
  refine ⟨B,Bp,bd,L,φ,Lt,φt.trans kt,(show φ.source⊆e.source by rw [φs];exact ks),φread,?_,?_⟩
  · intro b BL y p
    have G:Real.log (Γ y)≤B:=(abs_le.mp (bd y)).2
    have rt:-Real.log t<b-Real.log (Γ y):=by linarith only [G,BL,Lt]
    have re:Real.log (Γ y)-b<Real.log ε:=by linarith only [G,BL,Le]
    let y₀:=D.P.eval (Real.exp b) (W b y)
    obtain ⟨v,vr,vread⟩:=read _ rt y₀
    have expRead:Real.exp (-(b-Real.log (Γ y)))=Γ y*Real.exp (-b):=by
      rw [show -(b-Real.log (Γ y))=Real.log (Γ y)+(-b) by ring,Real.exp_add,Real.exp_log (gp y)]
    have rad:v.val=Γ y*Real.exp (-b):=vr.trans expRead
    have small:v.val<ε:=by
      rw [vr,show -(b-Real.log (Γ y))=Real.log (Γ y)-b by ring,←Real.exp_log ep]
      exact Real.exp_lt_exp.mpr re
    obtain ⟨h₀,ref⟩:=base (v,y₀)
    have undo:D.P.eval (-Real.exp b) y₀=W b y:=by
      dsimp [y₀]
      rw [←D.P.add,neg_add_cancel,D.P.zero]
    let v₀:=orientedStationaryTime up (-Real.exp b)
    have qflow:H.flow.eval v₀ (J v.val (0,y₀))=p:=by
      change _=J (Γ y*Real.exp (-b)) (-Real.exp b,W b y)
      exact (by simpa only [zero_add,undo,rad] using (flight v.val ⟨v.property.1,small⟩ (0,y₀) (-Real.exp b)).symm)
    let p₀:H.outside:=⟨J v.val (0,y₀),h₀⟩
    let hx:p∈H.outside:=qflow ▸ H.outside_stationary v₀ h₀
    let exactPoint:H.outside:=⟨p,hx⟩
    have same:H.actualOrbitProjection p₀=H.actualOrbitProjection exactPoint:=
      Quotient.sound (show (orbitSetoid H.flow H.outside).r p₀ exactPoint from ⟨v₀,qflow⟩)
    exact ⟨hx,(φread b y).trans (vread.trans (ref.trans same))⟩
  · intro s SL
    rw [φcut (Ici s),φcut (Ioi s)]
    exact ⟨(kclosed s SL).1,(kclosed s SL).2,(co s SL).1,(co s SL).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_counted_degenerate_end_owns_its_real_clock_zero_corotating_orbit_chart_and_every_late_closed_truncation
