import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_COMMUTED_FULL_JET_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_ALL_WORDS_SIGNED_SOURCE_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_SIGNED_LOCAL_TEST_INTEGRABLE_R2

/-! Original arbitrary nonlinear graph weak law, commuted on the
same true graph. This joins the actual filtered derivative word
identities with genuine compact support of the physical tests. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1850000 in
theorem actualGraph_original_nonlinear_all_word_weak_affine
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (o : IsOpen O)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (I : List Ix3) (hI : I≠[])
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u Ω)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (f : ∀ i,ContDiffOn ℝ ∞ (F i) O) (g : ContDiffOn ℝ ∞ G O)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (G∘actualGraphFullJetDisplay u) φ x)=0) :
    let A := actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u)
    let C := fun i=>(ActualGraphFullJetExpr.lower (F i) I).eval u
    let v := actualGraphIteratedAxisDerivative I u
    let gI := (ActualGraphFullJetExpr.wordFull G I).eval u
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      Integrable (stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C v i y) gI φ) volume ∧
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C v i y) gI φ x)=0 := by
  intro A C v gI
  let X := actualGraphFullJetDisplay u
  have Xc := actualGraph_true_jet_local_regular Ω u (I.length:WithTop ENat) uC
  have F₀ (i : Ix3) : ContDiffOn ℝ (I.length:WithTop ENat) (F i∘X) Ω :=
    ((f i).of_le (by simp)).comp Xc J
  have G₀ : ContDiffOn ℝ (I.length:WithTop ENat) (G∘X) Ω :=
    (g.of_le (by simp)).comp Xc J
  have W0 := actualGraph_differentiate_original_weak_all_words Ω I (fun i=>F i∘X) (G∘X) F₀ G₀ weak
  have F₁ (i : Ix3) : EqOn (fun y=>actualGraphOriginalAffineRow A C v i y)
      (actualGraphIteratedAxisDerivative I (F i∘X)) Ω := by
    have W := ActualGraphFullJetExpr.wordFull_eval (F i) I hI Ω O o u J uC (f i)
    intro x hx
    exact ((ActualGraphFullJetExpr.wordFull_reads_affine (F i) I u x).symm.trans (W hx))
  have G₁ : EqOn gI (actualGraphIteratedAxisDerivative I (G∘X)) Ω :=
    ActualGraphFullJetExpr.wordFull_eval G I hI Ω O o u J uC g
  have WC (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest Ω φ) :=
    actualGraph_weak_integrand_congr_flux_and_source Ω _ _ _ _
      (fun i x hx=>(F₁ i hx).symm) (fun x hx=>(G₁ hx).symm) W0 φ hφ
  have Fc (i : Ix3) : ContinuousOn (fun y=>actualGraphOriginalAffineRow A C v i y) Ω := by
    have p := actualGraph_original_axis_word_regular Ω I (F i∘X) 0 (by simpa only [zero_add,add_zero] using F₀ i)
    exact p.continuousOn.congr (F₁ i)
  have Gc : ContinuousOn gI Ω := by
    have p := actualGraph_original_axis_word_regular Ω I (G∘X) 0 (by simpa only [zero_add,add_zero] using G₀)
    exact p.continuousOn.congr G₁
  exact fun φ hφ=>⟨actualGraph_signedWeakIntegrand_local_continuous_integrable Ω _ gI Fc Gc φ hφ,WC φ hφ⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_nonlinear_all_word_weak_affine
