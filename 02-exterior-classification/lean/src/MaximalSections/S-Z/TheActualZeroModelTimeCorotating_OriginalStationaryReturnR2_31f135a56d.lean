import C30RTod5EveryLateDensityCorotatingCutHasItsLiteralOriginalInverseAndTheSameTrueClosedDeepTailR5
import C30RTod5TheSameDegenerateOrbitCollarHasAnExactSmoothDensityDepthAndCorotatingAngleBeforeTakingAnyCutsR6

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def c30rTod5DepthKeepingAngularTimeChange
    {C:Type*}[TopologicalSpace C]
    (P:ℝ→C→C)(pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(P₀:∀x,P 0 x=x)
    (add:∀s t x,P (s+t) x=P s (P t x))(a:ℝ→ℝ)(ac:Continuous a):
    (ℝ×C)≃ₜ(ℝ×C) := by
  let q:=a∘(@Prod.fst ℝ C)
  let E:=fun w:ℝ×C=>(w.1,P (q w) w.2)
  let F:=fun w:ℝ×C=>(w.1,P (-q w) w.2)
  have Q:Continuous q:=ac.comp continuous_fst
  refine ⟨⟨E,F,?_,?_⟩,continuous_fst.prodMk (pc.comp (Q.prodMk continuous_snd)),
      continuous_fst.prodMk (pc.comp (Q.neg.prodMk continuous_snd))⟩
  · intro z
    change (z.1,P (-q z) (P (q z) z.2))=z
    rw [←add,neg_add_cancel,P₀]
  · intro z
    change (z.1,P (q z) (P (-q z) z.2))=z
    rw [←add,add_neg_cancel,P₀]

theorem c30rTod5_both_directions_of_the_exact_depth_preserving_flow_recut_are_smooth
    {E V C:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V]
    [TopologicalSpace C][ChartedSpace V C] (I:ModelWithCorners ℝ E V) [IsManifold I ∞ C]
    (P:ℝ→C→C)(ps:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2))
    (P₀:∀x,P 0 x=x)(add:∀s t x,P (s+t) x=P s (P t x))(a:ℝ→ℝ)(as:ContDiff ℝ ∞ a):
    let K:=𝓘(ℝ,ℝ).prod I
    let φ:=c30rTod5DepthKeepingAngularTimeChange P ps.continuous P₀ add a as.continuous
    ContMDiff K K ∞ φ ∧ ContMDiff K K ∞ φ.symm := by
  intro K φ
  have f:ContMDiff K 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ C):=contMDiff_fst
  have s:ContMDiff K I ∞ (@Prod.snd ℝ C):=contMDiff_snd
  have q:ContMDiff K 𝓘(ℝ,ℝ) ∞ (a∘(@Prod.fst ℝ C)):=as.contMDiff.comp f
  have n:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t:ℝ=>-t):=contDiff_neg.contMDiff
  exact ⟨f.prodMk (ps.comp (q.prodMk s)),f.prodMk (ps.comp ((n.comp q).prodMk s))⟩

/-- A depth-preserving angular rebase changes no truncated subset of Q.
This is used to distinguish the old v=0 counted-angle re-label from
the actual zero of the new model clock. -/
theorem c30rTod5_a_depth_preserving_angular_rebase_retains_every_actual_open_and_closed_truncated_set
    {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C]
    (k:OpenPartialHomeomorph Q (ℝ×C))(U:(ℝ×C)≃ₜ(ℝ×C))
    (Uf:∀z,(U z).1=z.1)(Ub:∀z,(U.symm z).1=z.1)
    (d:ℝ)(kt:k.target=Ioi d×ˢ(univ:Set C)):
    let D:=k.trans U.toOpenPartialHomeomorph
    D.target=k.target ∧ D.source=k.source ∧
    ∀S:Set ℝ,D.symm '' (S×ˢ(univ:Set C))=k.symm '' (S×ˢ(univ:Set C)) := by
  intro D
  refine ⟨?_,?_,?_⟩
  · rw [show D=k.trans U.toOpenPartialHomeomorph from rfl,OpenPartialHomeomorph.trans_target,kt]
    ext x
    change (x∈univ ∧ U.symm x∈Ioi d×ˢ(univ:Set C))↔x∈Ioi d×ˢ(univ:Set C)
    simp only [mem_univ,true_and,mem_prod,and_true,Ub]
  · change (k.trans U.toOpenPartialHomeomorph).source=k.source
    simp
  · intro S
    ext q
    constructor
    · rintro ⟨z,Z,rfl⟩
      exact ⟨U.symm z,⟨by rw [Ub];exact Z.1,mem_univ _⟩,rfl⟩
    · rintro ⟨z,Z,rfl⟩
      refine ⟨U z,⟨by rw [Uf];exact Z.1,mem_univ _⟩,?_⟩
      change k.symm (U.symm (U z))=k.symm z
      rw [U.symm_apply_apply]

/-- At old v=0 the re-labelled angle is Φ_{−b}(y₀). At the actual
zero of the new normalized inverse-radius clock it instead reads
Φ_{−b}(P_{−e^b}(y₀)). This exact depth-preserving rebase remembers the
difference without assuming that the two flows commute. -/
theorem c30rTod5_the_new_zero_model_clock_reads_the_exact_old_stationary_orbit_phase_inside_its_same_corotating_angular_label
    {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C]
    (e k:OpenPartialHomeomorph Q (ℝ×C))(d:ℝ)(kt:k.target=Ioi d×ˢ(univ:Set C))
    (Γ:C→ℝ)
    (W:ℝ→C→C)(wc:Continuous (fun z:ℝ×C=>W z.1 z.2))(W₀:∀x,W 0 x=x)
    (Wa:∀s t x,W (s+t) x=W s (W t x))
    (P:ℝ→C→C)(pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(P₀:∀x,P 0 x=x)
    (Pa:∀s t x,P (s+t) x=P s (P t x))
    (Wi:∀s y,Γ (W s y)=Γ y)(Pi:∀s y,Γ (P s y)=Γ y)
    (old:∀ b y,k.symm (b,y)=e.symm (b-Real.log (Γ y),W b y)):
    ∃ Qnew:OpenPartialHomeomorph Q (ℝ×C),Qnew.source=k.source ∧ Qnew.target=k.target ∧
      (∀S:Set ℝ,Qnew.symm '' (S×ˢ(univ:Set C))=k.symm '' (S×ˢ(univ:Set C))) ∧
      ∀b y,Qnew.symm (b,y)=e.symm (b-Real.log (Γ y),P (Real.exp b) (W b y)) := by
  let A:=c30rTod5DepthKeepingAngularTimeChange W wc W₀ Wa id continuous_id
  let B:=c30rTod5DepthKeepingAngularTimeChange P pc P₀ Pa (fun b=>-(Real.exp b)) Real.continuous_exp.neg
  let C₀:=c30rTod5DepthKeepingAngularTimeChange W wc W₀ Wa (fun b:ℝ=>-b) continuous_neg
  let T:=A.trans (B.trans C₀)
  have Tf(z:ℝ×C):(T z).1=z.1:=rfl
  have Tb(z:ℝ×C):(T.symm z).1=z.1:=rfl
  let Qnew:=k.trans T.toOpenPartialHomeomorph
  obtain ⟨target,source,read⟩:=c30rTod5_a_depth_preserving_angular_rebase_retains_every_actual_open_and_closed_truncated_set k T Tf Tb d kt
  refine ⟨Qnew,source,target,read,?_⟩
  intro b y
  let Y:=P (Real.exp b) (W b y)
  have eq:Qnew.symm (b,y)=k.symm (b,W (-b) Y):=by
    change k.symm (b,W (-b) (P (-(-Real.exp b)) (W (-(-b)) y)))=_
    rw [neg_neg,neg_neg]
  rw [eq,old,Wi,show Γ Y=Γ y from (Pi _ _).trans (Wi _ _),←Wa,add_neg_cancel,W₀]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_both_directions_of_the_exact_depth_preserving_flow_recut_are_smooth
#print axioms EMClassification.Tod4.c30rTod5_the_new_zero_model_clock_reads_the_exact_old_stationary_orbit_phase_inside_its_same_corotating_angular_label