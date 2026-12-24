import TOD4_GRAPH_APPENDIX_ACTUAL_TRUE_CHAIN_TESTED_ROW_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_JET_L2_BUDGET_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_JET_SOURCE_INTEGRABLE_R3

/-! The genuine nonlinear weak chain rule on one physical
chart from one approximate 1-jet and one strong weak Hessian
approximation. Lower first-jet terms are actual projections
of that same jet, not independent scalar fields. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_smooth_honest_full_jet
    (u : SpaceModel→ℝ) (uC : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (actualGraphFullJetDisplay u) := by
  have D : ContDiff ℝ ∞ (fderiv ℝ u) := uC.fderiv_right (by simp)
  exact contDiff_id.prodMk (uC.prodMk (actualGraphWrittenDualCLM.contDiff.comp D))

theorem actualGraph_same_weak_chain_on_compact_jet
    (Ω : Opens SpaceModel)
    (hfin : (volume : Measure SpaceModel) Ω<⊤)
    (F : ActualGraphFullJet→ℝ) (O K : Set ActualGraphFullJet) (oO : IsOpen O)
    (hK : IsCompact K) (ko : K⊆O) (fC : ContDiffOn ℝ 2 F O)
    (u : SpaceModel→ℝ) (hu : Continuous u) (U : ℕ→SpaceModel→ℝ)
    (su : ∀ n,ContDiff ℝ ∞ (U n))
    (W : Ix3→Ix3→SpaceModel→ℝ) (i : Ix3)
    (JU : ∀ n x,x∈Ω→actualGraphFullJetDisplay (U n) x∈K)
    (Ju : ∀ x∈Ω,actualGraphFullJetDisplay u x∈K)
    (J₀ : TendstoUniformlyOn (fun n=>actualGraphFullJetDisplay (U n)) (actualGraphFullJetDisplay u) atTop Ω)
    (WL : ∀ j : Ix3,ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n x=>graphCoreHessian (U n) x i j) (W i j)) :
    let J := actualGraphFullJetDisplay u
    let V := fun j x=>fderiv ℝ u x (endUnitAxis j)
    TestedWeakDerivative volume Ω (endUnitAxis i) (F ∘ J) (actualGraphNonlinearRowDerivative F J V W i) ∧
    MemLp (actualGraphNonlinearRowDerivative F J V W i) 2 ((volume : Measure SpaceModel).restrict Ω) := by
  intro J V
  let Jn := fun n=>actualGraphFullJetDisplay (U n)
  have mj := actualGraph_original_jet_measurable u hu
  have mJ (n : ℕ) : Measurable (Jn n) := (actualGraph_smooth_honest_full_jet (U n) (su n)).continuous.measurable
  have f₁ (n : ℕ) : ContDiffOn ℝ 1 (F ∘ Jn n) Ω := by
    have Jc : ContDiff ℝ 1 (Jn n) :=
      (actualGraph_smooth_honest_full_jet (U n) (su n)).of_le (by simp)
    exact (fC.of_le (by norm_num)).comp Jc.contDiffOn (fun x hx=>ko (JU n x hx))
  have dF (n : ℕ) (x : SpaceModel) (hx : x∈Ω) : DifferentiableAt ℝ F (Jn n x) :=
    (fC.contDiffAt (oO.mem_nhds (ko (JU n x hx)))).differentiableAt (by decide)
  have F₀ := actualGraph_compact_jet_coefficient_native_L2 Ω Ω.isOpen.measurableSet hfin
    Jn J K hK F (fC.continuousOn.mono ko) mJ mj JU Ju J₀
  have dc (q : ActualGraphFullJet) :
      ContinuousOn (fun a=>fderiv ℝ F a q) K :=
    ((ContinuousLinearMap.apply ℝ ℝ q).continuous.comp_continuousOn
      (fC.continuousOn_fderiv_of_isOpen oO (by norm_num))).mono ko
  have X := actualGraph_compact_jet_coefficient_native_L2 Ω Ω.isOpen.measurableSet hfin
    Jn J K hK (fun a=>fderiv ℝ F a (endUnitAxis i,0,0)) (dc _) mJ mj JU Ju J₀
  have proj (n : ℕ) (x : SpaceModel) :
      (Jn n x).2.2 i=fderiv ℝ (U n) x (endUnitAxis i) := by
    change fderiv ℝ (U n) x ((EuclideanSpace.basisFun Ix3 ℝ) i)=_
    rw [←endUnitAxis_basis]
  have proj' (x : SpaceModel) : (J x).2.2 i=V i x := by
    change fderiv ℝ u x ((EuclideanSpace.basisFun Ix3 ℝ) i)=_
    rw [←endUnitAxis_basis]
  have Cproj : ContinuousOn (fun a : ActualGraphFullJet=>a.2.2 i) K :=
    ((show SpaceModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i).continuous.comp
      (continuous_snd.comp continuous_snd)).continuousOn
  have V' := actualGraph_compact_jet_coefficient_native_L2 Ω Ω.isOpen.measurableSet hfin
    Jn J K hK (fun a : ActualGraphFullJet=>a.2.2 i) Cproj mJ mj JU Ju J₀
  obtain ⟨C,hC,aC,bC,ma,mA,L⟩ := actualGraph_compact_jet_coefficient_common_uniform_budget
    Ω Ω.isOpen.measurableSet Jn J K hK (fun a=>fderiv ℝ F a (0,1,0)) (dc _) mJ mj JU Ju J₀
  have EV := ActualGraphScalarL2Trajectory.product_uniformOn (μ:=(volume : Measure SpaceModel))
    Ω Ω.isOpen.measurableSet (fun n=>(fun a=>fderiv ℝ F a (0,1,0))∘Jn n)
    ((fun a=>fderiv ℝ F a (0,1,0))∘J) V' ma mA C hC L aC bC
  have VC : ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n x=>fderiv ℝ (U n) x (endUnitAxis i)*fderiv ℝ F (Jn n x) (0,1,0))
      (fun x=>V i x*fderiv ℝ F (J x) (0,1,0)) := by
    simpa only [Function.comp_apply,proj,proj',mul_comm] using EV
  have WC (j : Ix3) : ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n x=>fderiv ℝ F (Jn n x) (0,0,endUnitAxis j)*graphCoreHessian (U n) x i j)
      (fun x=>fderiv ℝ F (J x) (0,0,endUnitAxis j)*W i j x) := by
    obtain ⟨C,hC,aC,bC,ma,mA,L⟩ := actualGraph_compact_jet_coefficient_common_uniform_budget
      Ω Ω.isOpen.measurableSet Jn J K hK (fun a=>fderiv ℝ F a (0,0,endUnitAxis j)) (dc _) mJ mj JU Ju J₀
    exact ActualGraphScalarL2Trajectory.product_uniformOn (μ:=(volume : Measure SpaceModel))
      Ω Ω.isOpen.measurableSet (fun n=>(fun a=>fderiv ℝ F a (0,0,endUnitAxis j))∘Jn n)
      ((fun a=>fderiv ℝ F a (0,0,endUnitAxis j))∘J) (WL j) ma mA C hC L aC bC
  exact actualGraph_same_nonlinear_scalar_row_tested_chain Ω F U J V W i su f₁ dF F₀ X VC WC

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_smooth_honest_full_jet
#print axioms EMClassification.Tod4.actualGraph_same_weak_chain_on_compact_jet
