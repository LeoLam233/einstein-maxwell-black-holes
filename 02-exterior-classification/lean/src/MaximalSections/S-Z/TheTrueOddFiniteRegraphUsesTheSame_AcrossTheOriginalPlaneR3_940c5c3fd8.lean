import C30RTod5TheActualOriginalNonstationaryWeakGraphFluxAndItsWholeLowerSourceHaveTheirOwnOppositeNormalParityOnTheTrueSignedMetricGermR3
import TOD4_GRAPH_ACTUAL_ODD_EXTENSION_JET_R2
import TOD4_GRAPH_ACTUAL_ODD_FACE_WEAK_PASS_R7

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Off the interface the given old half graph is reflected
with its own full spatial derivative. Only differentiability
on the genuine receiving room is used. -/
theorem c30rTod5_the_actual_odd_first_jet_reads_both_true_open_halves_without_a_global_half_graph_derivative
    (b:SpaceModel→ℝ)(b₀:∀x,x 0=0→b x=0)(x:SpaceModel)(x₀:x 0≠0)
    (d:∀y,y=x∨y=actualGraphFaceReflect x→0<y 0→DifferentiableAt ℝ b y):
    actualGraphOddJet b (actualGraphFaceReflect x)=actualGraphFaceJetReflect (actualGraphOddJet b x):=by
  have e:=actualGraph_oddExtensionHeight b b₀ x
  have j:=actualGraphFaceReflect_normal x
  unfold actualGraphOddJet actualGraphFaceJetReflect
  congr 1
  apply Prod.ext e
  apply PiLp.ext
  intro i
  change fderiv ℝ (actualGraphOddExtension b) (actualGraphFaceReflect x) (endUnitAxis i)=
    -actualGraphFaceReflect (WithLp.toLp 2 (fun l=>fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis l))) i
  rw [actualGraphFaceReflect_slot]
  change _= -(actualGraphFaceSign i*fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis i))
  rw [show -(actualGraphFaceSign i*fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis i))=
    (-actualGraphFaceSign i)*fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis i) by ring]
  rcases lt_or_gt_of_ne x₀ with lo|hi
  · have xp:0<actualGraphFaceReflect x 0:=by linarith only [lo,j]
    rw [actualGraph_oddExtensionDerivative_positive b _ xp,
      actualGraph_oddExtensionDerivative_negative b x lo (d _ (Or.inr rfl) xp)]
    calc
      _=(actualGraphFaceSign i*actualGraphFaceSign i)*
          fderiv ℝ b (actualGraphFaceReflect x) (endUnitAxis i):=by rw [actualGraphFaceReflect_sq,one_mul]
      _=_:=by ring
  · have xn:actualGraphFaceReflect x 0<0:=by linarith only [hi,j]
    have bg:DifferentiableAt ℝ b (actualGraphFaceReflect (actualGraphFaceReflect x)):=by
      rw [actualGraphFaceReflect_involutive]
      exact d _ (Or.inl rfl) hi
    rw [actualGraph_oddExtensionDerivative_negative b _ xn bg,actualGraphFaceReflect_involutive,
      actualGraph_oddExtensionDerivative_positive b _ hi]

theorem c30rTod5_the_true_positive_half_old_graph_has_the_same_first_jet_after_odd_placement
    (b:SpaceModel→ℝ)(x:SpaceModel)(xp:0<x 0):
    actualGraphOddJet b x=actualGraphFullJetDisplay b x:=by
  unfold actualGraphOddJet actualGraphFullJetDisplay
  congr 1
  apply Prod.ext (ite_eq_left xp.le)
  apply PiLp.ext
  intro i
  change fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis i)=
    (horizonWrittenDualVector (fderiv ℝ b x)) i
  rw [actualGraph_oddExtensionDerivative_positive b x xp]
  unfold horizonWrittenDualVector
  rw [endUnitAxis_basis]

def c30rTod5TrueOddLocalVerticalFlux (G:Cov2)(O:Set SpaceModel)(b:SpaceModel→ℝ)(x:SpaceModel)(i:Ix3):ℝ:=by
  classical
  exact if x∈O ∧ x 0≠0 then actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet b x) else 0

def c30rTod5TrueOddLocalVerticalSource (G:Cov2)(O:Set SpaceModel)(b:SpaceModel→ℝ)(x:SpaceModel):ℝ:=by
  classical
  exact if x∈O ∧ x 0≠0 then actualGraphVerticalOriginalLowerSource G (actualGraphOddJet b x) else 0

set_option maxHeartbeats 0 in
/-- From actual half maximal weak tests, the same local weak
equation on the doubled room follows by the genuine odd
parity of the four-flux and its height source. Values on the
plane can be erased because it has zero spatial volume. -/
theorem c30rTod5_the_real_old_half_graphs_own_nonstationary_weak_equation_passes_to_its_true_odd_regular_double
    (G:Cov2)(O K:Set SpaceModel)(Kc:IsCompact K)(KO:K⊆O)
    (Oinv:MapsTo actualGraphFaceReflect O O)(Kinv:MapsTo actualGraphFaceReflect K K)
    (b:SpaceModel→ℝ)(b₀:∀x,x 0=0→b x=0)(bD:∀x∈O,0<x 0→DifferentiableAt ℝ b x)
    (metrics:∀x∈O,x 0≠0→
      let J:=actualGraphOddJet b x
      (∀ᶠ L in 𝓝 J,IsUnit (G (actualGraphFaceJetSpacetime L)).det ∧
        actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect L))=
          G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect L))) ∧
      ∀i:Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) J ∧
        DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphFaceJetReflect J))
    (ψ:SpaceModel→ℝ)(ψC:ContDiff ℝ ∞ ψ)(ψs:tsupport ψ⊆K):
    let F:=c30rTod5TrueOddLocalVerticalFlux G O b
    let B:=c30rTod5TrueOddLocalVerticalSource G O b
    (∀i,IntegrableOn (fun x=>F x i) K volume)→IntegrableOn B K volume→
    Integrable (stationaryGraphWeakIntegrand F B ψ) volume→
    (∀φ:SpaceModel→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      tsupport φ⊆O∩actualGraphFaceHalf→
      (∫x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=0) →
    (∫x,stationaryGraphWeakIntegrand
      (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet b x))
      (actualGraphVerticalOriginalLowerSource G∘actualGraphOddJet b) ψ x)=0 :=by
  classical
  intro F B FI BI I half
  let R:=actualGraphFaceReflect
  have refl(x:SpaceModel):(R x∈O ∧ R x 0≠0)↔(x∈O ∧ x 0≠0):=by
    have a:R (R x)=x:=actualGraphFaceReflect_involutive x
    have t:R x 0= -x 0:=actualGraphFaceReflect_normal x
    constructor
    · intro h
      exact ⟨a ▸ Oinv h.1,fun z=>h.2 (by rw [t,z,neg_zero])⟩
    · intro h
      exact ⟨Oinv h.1,fun z=>h.2 (by rw [t,neg_eq_zero] at z;exact z)⟩
  have sign(x:SpaceModel):
      (∀i,F (R x) i= -(actualGraphFaceSign i)*F x i) ∧ B (R x)= -B x:=by
    by_cases X:x∈O ∧ x 0≠0
    · have RX: R x∈O ∧ R x 0≠0:=(refl x).mpr X
      have jet:actualGraphOddJet b (R x)=actualGraphFaceJetReflect (actualGraphOddJet b x):=
        c30rTod5_the_actual_odd_first_jet_reads_both_true_open_halves_without_a_global_half_graph_derivative
          b b₀ x X.2 (fun y h z=>bD y (h.elim (fun k=>k.symm ▸ X.1) (fun k=>k.symm ▸ RX.1)) z)
      have s:=c30rTod5_the_true_nonstationary_graph_flux_and_lower_source_have_both_parities_on_the_same_open_reflected_metric_germ
        G (actualGraphOddJet b x) (metrics x X.1 X.2).1 (metrics x X.1 X.2).2
      refine ⟨fun i=>?_,?_⟩
      · simpa only [F,c30rTod5TrueOddLocalVerticalFlux,if_pos X,if_pos RX,jet] using s.1 i
      · simpa only [B,c30rTod5TrueOddLocalVerticalSource,if_pos X,if_pos RX,jet] using s.2
    · have RX:¬(R x∈O ∧ R x 0≠0):=fun h=>X ((refl x).mp h)
      exact ⟨fun i=>by simp [F,c30rTod5TrueOddLocalVerticalFlux,X,RX],
        by simp [B,c30rTod5TrueOddLocalVerticalSource,X,RX]⟩
  have H(φ:SpaceModel→ℝ)(φC:ContDiff ℝ ∞ φ)(φK:HasCompactSupport φ)
      (φs:tsupport φ⊆O∩actualGraphFaceHalf):(∫x,stationaryGraphWeakIntegrand F B φ x)=0:=by
    rw [show (∫x,stationaryGraphWeakIntegrand F B φ x)=
        (∫x,stationaryGraphWeakIntegrand
          (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
          (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x) from ?_]
    · exact half φ φC φK φs
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      by_cases X:x∈tsupport φ
      · have P:0<x 0:=(φs X).2
        have J:=c30rTod5_the_true_positive_half_old_graph_has_the_same_first_jet_after_odd_placement b x P
        have T:x∈O ∧ x 0≠0:=⟨(φs X).1,P.ne'⟩
        simp only [stationaryGraphWeakIntegrand,F,B,c30rTod5TrueOddLocalVerticalFlux,c30rTod5TrueOddLocalVerticalSource,
          if_pos T,J,Function.comp_apply]
      · rw [actualGraphFace_integrand_vanish_of_no_support F B φ x X,
          actualGraphFace_integrand_vanish_of_no_support _ _ φ x X]
  have odd:=actualGraphFace_true_odd_weak_pass O K Kc KO Kinv F B ψ ψC ψs FI BI I
    (fun x=>(sign x).1) (fun x=>(sign x).2) H
  rw [←odd]
  apply integral_congr_ae
  filter_upwards [actualGraphFace_ae_nonzero_normal] with x x₀
  by_cases X:x∈tsupport ψ
  · have T:x∈O ∧ x 0≠0:=⟨KO (ψs X),x₀⟩
    simp only [stationaryGraphWeakIntegrand,F,B,c30rTod5TrueOddLocalVerticalFlux,c30rTod5TrueOddLocalVerticalSource,
      if_pos T,Function.comp_apply]
  · rw [actualGraphFace_integrand_vanish_of_no_support _ _ ψ x X,
      actualGraphFace_integrand_vanish_of_no_support F B ψ x X]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_odd_first_jet_reads_both_true_open_halves_without_a_global_half_graph_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_real_old_half_graphs_own_nonstationary_weak_equation_passes_to_its_true_odd_regular_double
