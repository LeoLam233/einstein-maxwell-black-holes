import C30RTod5TheActualZeroNormalizedDegenerateClockSliceReadsExactlyItsOwnRetimedOrbitCollarAndAllTrueLateCutsR3
import C30RTod5TheLiteralStationaryPhaseInverseOfTheActualClockZeroCollarPaysBothSmoothDirectionsInTheOriginalPhysicalOrbitAtlas
import C30RTod5TheAlreadyCountedNormalizedOrdinaryWriterPaysBothSmoothDirectionsOfItsVerySameLateLogarithmicOrbitChart

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)

theorem c30rTod5_the_fixed_normalized_degenerate_counted_writer_owns_its_one_actual_zero_clock_in_both_original_smooth_orbit_directions_and_on_every_late_cut
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
    [ChartedSpace (ℝ×ℝ) ↥c.val][IsManifold I₂ ∞ ↥c.val]
    (J:ℝ→ℝ×↥c.val→M)
    (ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
    (base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,
      ∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)
    (up:Bool)(ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
      J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (t:ℝ)(tp:0<t)(ta:t<D.a)(et:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
    (eclosed:∀a,-Real.log t<a→IsClosed (e.symm '' (Ici a×ˢ(univ:Set ↥c.val))))
    (eread:∀a,-Real.log t<a→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (r,y))
    (δ:ℝ)(δp:0<δ)
    (rooms:∀r∈Ioo (0:ℝ) δ,∀y:↥c.val,
      let F:=fun w:ℝ×(ℝ×↥c.val)=>J w.1 w.2
      ∃U:OpenPartialHomeomorph (ℝ×(ℝ×↥c.val)) M,
        (r,0,y)∈U.source ∧ EqOn F U U.source ∧
        (∀z∈U.source,ContMDiffAt (RModel.prod (RModel.prod I₂)) STModel ∞ F z ∧
          ContMDiffAt STModel (RModel.prod (RModel.prod I₂)) ∞ U.symm (F z)))
    (Γ:↥c.val→ℝ)(gs:ContMDiff I₂ RModel ∞ Γ)(gp:∀y,0<Γ y)
    (W:ℝ→↥c.val→↥c.val)
    (ws:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×↥c.val=>W z.1 z.2))
    (W₀:∀y,W 0 y=y)(Wa:∀s t y,W (s+t) y=W s (W t y))(Wi:∀s y,Γ (W s y)=Γ y)
    (Pi:∀s y,Γ (D.P.eval s y)=Γ y) :
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    let K:=RModel.prod I₂
    ∃ (τ X:M→ℝ)(w B l:ℝ)(k:OpenPartialHomeomorph Q (ℝ×↥c.val)),
      0<w ∧ 0≤B ∧ k.target=Ioi l×ˢ(univ:Set ↥c.val) ∧ k.source⊆e.source ∧
      ContMDiffOn CutModel K ∞ k k.source ∧ ContMDiffOn K CutModel ∞ k.symm k.target ∧
      (∀p∈H.outside,∀s,τ (H.flow.eval s p)=s+τ p ∧ X (H.flow.eval s p)=X p) ∧
      (∀r∈Ioo (0:ℝ) w,∀s y,X (J r (s,y))=r/Γ y ∧ τ (J r (s,y))=orientedStationaryTime up (s+Γ y/r)) ∧
      (∀b>l,∀y:↥c.val,
        let p:=J (Γ y*Real.exp (-b)) (-Real.exp b,W b y)
        ∃h:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ τ p=0 ∧ X p=Real.exp (-b)) ∧
      ∀s>l,IsClosed (k.symm '' (Ici s×ˢ(univ:Set ↥c.val))) ∧ IsOpen (k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))) ∧
        e.symm '' (Ioi (s+B)×ˢ(univ:Set ↥c.val))⊆k.symm '' (Ioi s×ˢ(univ:Set ↥c.val)) ∧
        k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))⊆e.symm '' (Ioi (s-B)×ˢ(univ:Set ↥c.val)) := by
  classical
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro K
  let C:=↥c.val
  let P:=D.P.eval
  let Φ (p:C×ℝ):C:=W p.2 p.1
  obtain ⟨τ,X,w,ε₀,wp,ep₀,aff,native,exactClock⟩:=
    the_same_physical_counted_degenerate_writer_realizes_its_final_positive_density_radius_and_its_exact_stationary_model_clock_on_the_entire_deep_angular_cylinder
      R c D e t tp ta et eread J base up ε ep flight Γ gp gs.continuous Pi Φ Wi
  obtain ⟨B,Bp,Bd,L,k,Lt,kt,ks,kread,event,late⟩:=
    c30rTod5_the_same_counted_degenerate_end_owns_its_real_clock_zero_corotating_orbit_chart_and_every_late_closed_truncation
      R c D e t et eclosed eread Γ gs.continuous gp W ws.continuous W₀ Wa Wi ps.continuous Pi J base up ε ep flight
  let A:=max (max (-Real.log t) (-Real.log ε)) (-Real.log δ)
  let l:=max (max L (A+B)) (-Real.log ε₀)+1
  have lL:L<l:=(le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
  have lA:A+B<l:=(le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
  have lx:-Real.log ε₀<l:=(le_max_right _ _).trans_lt (lt_add_one _)
  let target:Set (ℝ×C):=Ioi l×ˢuniv
  have targetO:IsOpen target:=isOpen_Ioi.prod isOpen_univ
  let E:=k.trans (OpenPartialHomeomorph.ofSet target targetO)
  have etg:E.target=target:=by
    change (k.trans (OpenPartialHomeomorph.ofSet target targetO)).target=target
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_self_of_subset_left (by
      intro z hz
      change z∈k.target
      rw [kt]
      exact ⟨lL.trans hz.1,mem_univ _⟩)
  have Es:E.source⊆e.source:=fun _ h=>ks h.1
  have Einv(z:ℝ×C):E.symm z=k.symm z:=rfl
  let G:=c30rTod5TrueClockZeroCorotatingEndCoordinateChange Γ gs.continuous gp
     W ws.continuous W₀ Wa Wi P ps.continuous D.P.zero D.P.add
  obtain ⟨Gf,Gi⟩:=c30rTod5_the_actual_zero_clock_corotating_coordinate_change_and_its_inverse_are_smooth_in_the_original_model
    I₂ Γ gs gp W ws W₀ Wa Wi P ps D.P.zero D.P.add
  have gr(b:ℝ)(y:C):G.symm (b,y)=(b-Real.log (Γ y),P (Real.exp b) (W b y)):=
    c30rTod5_the_true_clock_zero_angular_inverse_has_its_literal_old_stationary_phase
      Γ gs.continuous gp W ws.continuous W₀ Wa Wi P ps.continuous D.P.zero D.P.add Pi b y
  have same:EqOn E.symm (e.symm ∘ G.symm) E.target:=by
    rintro ⟨b,y⟩ _
    change E.symm (b,y)=e.symm (G.symm (b,y))
    rw [Einv,gr,kread]
  have old(z:ℝ×C)(hz:z∈E.target):
      G.symm z∈e.target ∧ ContMDiffAt K CutModel ∞ e.symm (G.symm z) ∧
      ContMDiffAt CutModel K ∞ e (E.symm z) := by
    obtain ⟨b,y⟩:=z
    have bl:l<b:=by rw [etg] at hz;exact hz.1
    have hb:A<b-Real.log (Γ y):=by linarith only [bl,lA,(abs_le.mp (Bd y)).2]
    have into:G.symm (b,y)∈e.target:=by
      rw [gr,et]
      exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hb,mem_univ _⟩
    have p:=c30rTod5_the_same_log_orbit_chart_is_smooth_deep_inside_every_already_normalized_counted_ordinary_writer
      R D (fun z:ℝ×(ℝ×C)=>J z.1 z.2) ps base up ε ep flight e t tp ta et eread δ δp rooms
      (b-Real.log (Γ y)) hb (P (Real.exp b) (W b y))
    refine ⟨into,?_,?_⟩
    · rw [gr];exact p.1
    · rw [same hz,Function.comp_apply,gr];exact p.2
  have forth:EqOn E (G∘e) E.source:=by
    intro q h
    have q' := E.left_inv h
    have qeq:e.symm (G.symm (E q))=q:=(same (E.map_source h)).symm.trans q'
    have coords:e q=G.symm (E q):=(congrArg e qeq.symm).trans (e.right_inv (old (E q) (E.map_source h)).1)
    change E q=G (e q)
    rw [coords,G.apply_symm_apply]
  have EF:ContMDiffOn CutModel K ∞ E E.source:=by
    intro q h
    have p:ContMDiffAt CutModel K ∞ e q:=E.left_inv h ▸ (old (E q) (E.map_source h)).2.2
    exact ((Gf (e q)).comp q p).contMDiffWithinAt.congr forth (forth h)
  have EI:ContMDiffOn K CutModel ∞ E.symm E.target:=by
    intro z h
    exact (((old z h).2.1).comp z (Gi z)).contMDiffWithinAt.congr same (same h)
  refine ⟨τ,X,w,B,l,E,wp,Bp,etg,Es,EF,EI,aff,native,?_,?_⟩
  · intro b hb y p
    obtain ⟨hp,ref⟩:=event b (lL.trans hb) y
    have ep:Real.exp (-b)<ε₀:=
      (Real.exp_lt_exp.mpr (show -b<Real.log ε₀ by linarith only [hb,lx])).trans_eq (Real.exp_log ep₀)
    have good:=exactClock (Real.exp (-b)) ⟨Real.exp_pos _,ep⟩ 0 y
    have inv:1/Real.exp (-b)=Real.exp b:=by rw [Real.exp_neg,one_div,inv_inv]
    dsimp only [Φ] at good
    rw [Real.log_exp,neg_neg,inv,zero_sub,Wi] at good
    have z:orientedStationaryTime up 0=0:=by cases up <;> simp [orientedStationaryTime]
    exact ⟨hp,(Einv _).trans ref,good.2.1.trans z,good.1⟩
  · intro s hs
    have e(S:Set ℝ):E.symm '' (S×ˢ(univ:Set C))=k.symm '' (S×ˢ(univ:Set C)):=rfl
    rw [e (Ici s),e (Ioi s)]
    exact late s (lL.trans hs)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_normalized_degenerate_counted_writer_owns_its_one_actual_zero_clock_in_both_original_smooth_orbit_directions_and_on_every_late_cut
