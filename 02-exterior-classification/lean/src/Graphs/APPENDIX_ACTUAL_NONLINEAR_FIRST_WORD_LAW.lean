import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_SAME_NONDIVERGENCE

/-! A genuine nonlinear area equation differentiated once.
The derivative of the height source remains as an actual drift
and lower source; it does not disappear at a reflected face.
The principal matrix is the same F_p on the original jet. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphJetLowerAlongAxis (H : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ)
    (k : Ix3) (x : SpaceModel) : ℝ :=
  let D := fderiv ℝ H (actualGraphFullJetDisplay u x)
  D (endUnitAxis k,0,0)+actualGraphAxisDerivative k u x*D (0,1,0)

theorem actualGraph_true_jet_C1_of_original_C2
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (actualGraphFullJetDisplay u) Ω := by
  unfold actualGraphFullJetDisplay
  have U₁ := uC.of_le (by norm_num : (1:WithTop ENat)≤2)
  have V : ContDiffOn ℝ 1 (fderiv ℝ u) Ω :=
    uC.fderiv_of_isOpen Ω.isOpen (by norm_num : (1:WithTop ENat)+1≤2)
  exact contDiffOn_id.prodMk (U₁.prodMk (actualGraphWrittenDualCLM.contDiff.comp_contDiffOn V))

theorem actualGraph_true_jet_derivative_reads_same_commuted_top
    (H : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ)
    (x : SpaceModel) (k : Ix3) (hH : DifferentiableAt ℝ H (actualGraphFullJetDisplay u x))
    (uC : ContDiffAt ℝ 2 u x) :
    actualGraphAxisDerivative k (H∘actualGraphFullJetDisplay u) x=
      (∑ j : Ix3,fderiv ℝ H (actualGraphFullJetDisplay u x) (0,0,endUnitAxis j)*
        actualGraphAxisDerivative j (actualGraphAxisDerivative k u) x)+
      actualGraphJetLowerAlongAxis H u k x := by
  have v := actualGraph_same_smooth_jet_chain H u x k hH (uC.differentiableAt (by norm_num))
    ((uC.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  have e (j : Ix3) : (fderiv ℝ (fun y=>fderiv ℝ u y (endUnitAxis j)) x) (endUnitAxis k)=
      actualGraphAxisDerivative j (actualGraphAxisDerivative k u) x :=
    actualGraph_C2_actual_axes_commute u x uC j k
  simp only [e] at v
  simpa only [actualGraphAxisDerivative,chartDirectional,actualGraphJetLowerAlongAxis,add_comm,add_left_comm] using v

theorem actualGraph_weak_integrand_congr_flux_and_source
    (Ω : Opens SpaceModel) (F F' : SpaceModel→Ix3→ℝ) (G G' : SpaceModel→ℝ)
    (e : ∀ i,EqOn (fun x=>F x i) (fun x=>F' x i) Ω) (j : EqOn G G' Ω)
    (w : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand F G φ x)=0) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand F' G' φ x)=0 := by
  intro φ hφ
  have h : ∀ x,stationaryGraphWeakIntegrand F' G' φ x=stationaryGraphWeakIntegrand F G φ x := by
    intro x
    unfold stationaryGraphWeakIntegrand
    by_cases hx : x∈Ω
    · simp_rw [←e _ hx,←j hx]
    · have p : x∉tsupport φ := fun h=>hx (hφ.2.2 h)
      simp [fderiv_of_notMem_tsupport ℝ p,image_eq_zero_of_notMem_tsupport p]
  rw [funext h]
  exact w φ hφ

set_option maxHeartbeats 1150000 in
theorem actualGraph_true_first_nonlinear_word_preserves_top_symbol
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (o : IsOpen O)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (k : Ix3) (uC : ContDiffOn ℝ 2 u Ω)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (f : ∀ i,ContDiffOn ℝ 1 (F i) O) (g : ContDiffOn ℝ 1 G O)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (G∘actualGraphFullJetDisplay u) φ x)=0) :
    let A := actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u)
    let C := fun i=>actualGraphJetLowerAlongAxis (F i) u k
    let b := fun j x=>fderiv ℝ G (actualGraphFullJetDisplay u x) (0,0,endUnitAxis j)
    let c := actualGraphJetLowerAlongAxis G u k
    let v := actualGraphAxisDerivative k u
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C v i y)
        (fun y=>(∑ j : Ix3,b j y*actualGraphAxisDerivative j v y)+c y) φ x)=0 := by
  intro A C b c v
  let X := actualGraphFullJetDisplay u
  have Xc := actualGraph_true_jet_C1_of_original_C2 Ω u uC
  have fc (i : Ix3) : ContDiffOn ℝ 1 (F i∘X) Ω := (f i).comp Xc J
  have gc : ContDiffOn ℝ 1 (G∘X) Ω := g.comp Xc J
  have W := actualGraph_actual_weak_flux_differentiates Ω (fun i=>F i∘X) (G∘X)
    fc gc weak (endUnitAxis k)
  apply actualGraph_weak_integrand_congr_flux_and_source Ω _ _ _ _ ?_ ?_ W
  · intro i x hx
    exact actualGraph_true_jet_derivative_reads_same_commuted_top (F i) u x k
      (((f i).contDiffAt (o.mem_nhds (J hx))).differentiableAt (by norm_num))
      (uC.contDiffAt (Ω.isOpen.mem_nhds hx))
  · intro x hx
    exact actualGraph_true_jet_derivative_reads_same_commuted_top G u x k
      ((g.contDiffAt (o.mem_nhds (J hx))).differentiableAt (by norm_num))
      (uC.contDiffAt (Ω.isOpen.mem_nhds hx))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_jet_C1_of_original_C2
#print axioms EMClassification.Tod4.actualGraph_true_first_nonlinear_word_preserves_top_symbol
