import C30RTod5TheActualZeroModelTimeCorotatingAngleRebasesTheOldCountedLabelByExactlyTheOriginalStationaryReturnR2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The physical zero-clock angular rebase is a composition of three
of the exact genuine flow maps. The large real time e^b is a smooth
coordinate function, not a separate endpoint cut. -/
def c30rTod5TrueClockZeroCorotatingEndCoordinateChange
    {C:Type*}[TopologicalSpace C]
    (Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)
    (W:ℝ→C→C)(wc:Continuous (fun z:ℝ×C=>W z.1 z.2))(W₀:∀y,W 0 y=y)
    (Wa:∀s t y,W (s+t) y=W s (W t y))(Wi:∀s y,Γ (W s y)=Γ y)
    (P:ℝ→C→C)(pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(P₀:∀y,P 0 y=y)
    (Pa:∀s t y,P (s+t) y=P s (P t y)):
    (ℝ×C)≃ₜ(ℝ×C) :=
  let L:=c30rTod5ActualDegenerateLogCorotatingHomeomorph Γ gc gp W wc W₀ Wa Wi
  let A:=c30rTod5DepthKeepingAngularTimeChange W wc W₀ Wa id continuous_id
  let B:=c30rTod5DepthKeepingAngularTimeChange P pc P₀ Pa (fun b=>-(Real.exp b)) Real.continuous_exp.neg
  let K:=c30rTod5DepthKeepingAngularTimeChange W wc W₀ Wa (fun b:ℝ=>-b) continuous_neg
  L.trans (A.trans (B.trans K))

theorem c30rTod5_the_actual_zero_clock_corotating_coordinate_change_and_its_inverse_are_smooth_in_the_original_model
    {E V C:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V]
    [TopologicalSpace C][ChartedSpace V C] (I:ModelWithCorners ℝ E V) [IsManifold I ∞ C]
    (Γ:C→ℝ)(gs:ContMDiff I 𝓘(ℝ,ℝ) ∞ Γ)(gp:∀y,0<Γ y)
    (W:ℝ→C→C)(ws:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>W z.1 z.2))(W₀:∀y,W 0 y=y)
    (Wa:∀s t y,W (s+t) y=W s (W t y))(Wi:∀s y,Γ (W s y)=Γ y)
    (P:ℝ→C→C)(ps:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2))(P₀:∀y,P 0 y=y)
    (Pa:∀s t y,P (s+t) y=P s (P t y)):
    let K:=𝓘(ℝ,ℝ).prod I
    let G:=c30rTod5TrueClockZeroCorotatingEndCoordinateChange Γ gs.continuous gp
      W ws.continuous W₀ Wa Wi P ps.continuous P₀ Pa
    ContMDiff K K ∞ G ∧ ContMDiff K K ∞ G.symm := by
  intro K G
  obtain ⟨ls,li⟩:=c30rTod5_the_density_log_corotating_end_relabel_and_its_actual_inverse_are_both_smooth
    I Γ gs gp W ws W₀ Wa Wi
  obtain ⟨as,ai⟩:=c30rTod5_both_directions_of_the_exact_depth_preserving_flow_recut_are_smooth
    I W ws W₀ Wa id contDiff_id
  obtain ⟨bs,bi⟩:=c30rTod5_both_directions_of_the_exact_depth_preserving_flow_recut_are_smooth
    I P ps P₀ Pa (fun b=>-(Real.exp b)) Real.contDiff_exp.neg
  obtain ⟨ks,ki⟩:=c30rTod5_both_directions_of_the_exact_depth_preserving_flow_recut_are_smooth
    I W ws W₀ Wa (fun b=>-b) contDiff_neg
  exact ⟨(ks.comp (bs.comp as)).comp ls,((li.comp ai).comp bi).comp ki⟩

theorem c30rTod5_the_same_physical_zero_clock_end_chart_is_smooth_in_both_directions_as_a_true_original_orbit_chart
    {Q C E V EQ VQ:Type*}[TopologicalSpace Q][TopologicalSpace C]
    [NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V][ChartedSpace V C]
    [NormedAddCommGroup EQ][NormedSpace ℝ EQ][TopologicalSpace VQ][ChartedSpace VQ Q]
    (I:ModelWithCorners ℝ E V)(IQ:ModelWithCorners ℝ EQ VQ)
    [IsManifold I ∞ C][IsManifold IQ ∞ Q]
    (old q:OpenPartialHomeomorph Q (ℝ×C))(G:(ℝ×C)≃ₜ(ℝ×C)) :
    let K:=𝓘(ℝ,ℝ).prod I
    ContMDiffOn IQ K ∞ old old.source→ContMDiffOn K IQ ∞ old.symm old.target→
    ContMDiff K K ∞ G→ContMDiff K K ∞ G.symm→
    q.source⊆old.source→MapsTo G.symm q.target old.target→
    EqOn q (G∘old) q.source→EqOn q.symm (old.symm∘G.symm) q.target→
    ContMDiffOn IQ K ∞ q q.source ∧ ContMDiffOn K IQ ∞ q.symm q.target := by
  intro K es ei gs gi ss si fw bw
  have fg:ContMDiffOn K K ∞ G (univ:Set (ℝ×C)):=gs.contMDiffOn
  exact ⟨(fg.comp (es.mono ss) (fun _ _=>mem_univ _)).congr fw,
    (ei.comp gi.contMDiffOn si).congr bw⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_zero_clock_corotating_coordinate_change_and_its_inverse_are_smooth_in_the_original_model
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_zero_clock_end_chart_is_smooth_in_both_directions_as_a_true_original_orbit_chart
