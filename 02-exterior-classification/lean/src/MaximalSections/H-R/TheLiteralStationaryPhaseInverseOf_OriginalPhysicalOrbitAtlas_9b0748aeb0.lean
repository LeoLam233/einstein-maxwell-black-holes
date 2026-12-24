import C30RTod5TheTrueClockZeroCorotatingLogarithmIsSmoothInBothDirectionsInTheSameOriginalOrbitAtlas

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem c30rTod5_the_true_clock_zero_angular_inverse_has_its_literal_old_stationary_phase
    {C:Type*}[TopologicalSpace C]
    (Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)
    (W:ℝ→C→C)(wc:Continuous (fun z:ℝ×C=>W z.1 z.2))(W₀:∀y,W 0 y=y)
    (Wa:∀s t y,W (s+t) y=W s (W t y))(Wi:∀s y,Γ (W s y)=Γ y)
    (P:ℝ→C→C)(pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(P₀:∀y,P 0 y=y)
    (Pa:∀s t y,P (s+t) y=P s (P t y))(Pi:∀s y,Γ (P s y)=Γ y)
    (b:ℝ)(y:C) :
    (c30rTod5TrueClockZeroCorotatingEndCoordinateChange Γ gc gp W wc W₀ Wa Wi P pc P₀ Pa).symm (b,y)=
      (b-Real.log (Γ y),P (Real.exp b) (W b y)) := by
  let z:=W (-b) (P (-( -Real.exp b)) (W (-(-b)) y))
  change (b-Real.log (Γ z),W b z)=_
  dsimp only [z]
  rw [neg_neg,neg_neg,Wi,Pi,Wi,←Wa,add_neg_cancel,W₀]

/-- The same inverse formula which is used to identify the represented
physical event also determines the forward chart and both smooth germs.
No second open collar or inverse is selected. -/
theorem c30rTod5_the_same_physical_zero_clock_inverse_formula_pays_both_native_smooth_orbit_directions
    {Q C E V EQ VQ:Type*}[TopologicalSpace Q][TopologicalSpace C]
    [NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V][ChartedSpace V C]
    [NormedAddCommGroup EQ][NormedSpace ℝ EQ][TopologicalSpace VQ][ChartedSpace VQ Q]
    (I:ModelWithCorners ℝ E V)(IQ:ModelWithCorners ℝ EQ VQ)[IsManifold I ∞ C][IsManifold IQ ∞ Q]
    (e k:OpenPartialHomeomorph Q (ℝ×C))(d B L:ℝ)
    (od:e.target=Ioi d×ˢ(univ:Set C))(nd:k.target=Ioi L×ˢ(univ:Set C))
    (s:k.source⊆e.source)(a:d+B<L)
    (Γ:C→ℝ)(gs:ContMDiff I 𝓘(ℝ,ℝ) ∞ Γ)(gp:∀y,0<Γ y)(gB:∀y,Real.log (Γ y)≤B)
    (W:ℝ→C→C)(ws:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>W z.1 z.2))
    (W₀:∀y,W 0 y=y)(Wa:∀s t y,W (s+t) y=W s (W t y))(Wi:∀s y,Γ (W s y)=Γ y)
    (P:ℝ→C→C)(ps:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2))
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))(Pi:∀s y,Γ (P s y)=Γ y)
    (reading:∀b y,k.symm (b,y)=e.symm (b-Real.log (Γ y),P (Real.exp b) (W b y))) :
    let K:=𝓘(ℝ,ℝ).prod I
    ContMDiffOn IQ K ∞ e e.source→ContMDiffOn K IQ ∞ e.symm e.target→
    ContMDiffOn IQ K ∞ k k.source ∧ ContMDiffOn K IQ ∞ k.symm k.target := by
  intro K es ei
  let G:=c30rTod5TrueClockZeroCorotatingEndCoordinateChange Γ gs.continuous gp
    W ws.continuous W₀ Wa Wi P ps.continuous P₀ Pa
  have eq (b:ℝ)(y:C):G.symm (b,y)=(b-Real.log (Γ y),P (Real.exp b) (W b y)):=
    c30rTod5_the_true_clock_zero_angular_inverse_has_its_literal_old_stationary_phase
      Γ gs.continuous gp W ws.continuous W₀ Wa Wi P ps.continuous P₀ Pa Pi b y
  have back:EqOn k.symm (e.symm ∘ G.symm) k.target:=by
    rintro ⟨b,y⟩ _
    change k.symm (b,y)=e.symm (G.symm (b,y))
    rw [eq]
    exact reading b y
  have into:MapsTo G.symm k.target e.target:=by
    rintro ⟨b,y⟩ h
    rw [nd] at h
    have hb:L<b:=h.1
    rw [od,eq]
    exact ⟨show d<b-Real.log (Γ y) by linarith only [hb,a,gB y],mem_univ _⟩
  have forth:EqOn k (G∘e) k.source:=by
    intro q h
    have q' := (back (k.map_source h)).symm.trans (k.left_inv h)
    have eq':e q=G.symm (k q):=by
      have qeq:e.symm (G.symm (k q))=q:=q'
      calc
        e q=e (e.symm (G.symm (k q))):=congrArg e qeq.symm
        _=G.symm (k q):=e.right_inv (into (k.map_source h))
    change k q=G (e q)
    rw [eq',G.apply_symm_apply]
  obtain ⟨gf,gi⟩:=c30rTod5_the_actual_zero_clock_corotating_coordinate_change_and_its_inverse_are_smooth_in_the_original_model
    I Γ gs gp W ws W₀ Wa Wi P ps P₀ Pa
  exact c30rTod5_the_same_physical_zero_clock_end_chart_is_smooth_in_both_directions_as_a_true_original_orbit_chart
    I IQ e k G es ei gf gi s into forth back

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_clock_zero_angular_inverse_has_its_literal_old_stationary_phase
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_zero_clock_inverse_formula_pays_both_native_smooth_orbit_directions
