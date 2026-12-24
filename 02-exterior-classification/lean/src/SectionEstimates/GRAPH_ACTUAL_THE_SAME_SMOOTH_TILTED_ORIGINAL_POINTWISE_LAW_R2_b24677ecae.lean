import TOD4_GRAPH_ACTUAL_TILTED_SAME_NONSTATIONARY_EQUATION_LIMIT_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FIRST_WORD_LAW
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CLASSICAL_DIVERGENCE_R3
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 3100000 in
/-- The written tilted equation has a smooth flux and its true
nonstationary time source. The weak equation on this same open
chart forces the ordinary divergence to equal that same source.
Subtracting two tests with the very same current cancels the
spatial derivative terms; a continuous residual vanishes
everywhere, not just outside a null set. -/
theorem actualGraph_written_nonstationary_weak_current_reads_its_own_continuous_pointwise_divergence
    (Ω : Opens SpaceModel) (A : Ix3→SpaceModel→ℝ) (S : SpaceModel→ℝ)
    (AC : ∀ i,ContDiffOn ℝ 1 (A i) Ω) (SC : ContinuousOn S Ω)
    (weak : ∀ ψ : SpaceModel→ℝ,SmoothLocalTest Ω ψ→
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>A i x) S ψ x)=0) :
    ∀ x∈Ω,(∑ i : Ix3,chartDirectional (endUnitAxis i) (A i) x)=S x := by
  let Q := fun x=>∑ i : Ix3,chartDirectional (endUnitAxis i) (A i) x
  let W := fun (B φ : SpaceModel→ℝ)=>stationaryGraphWeakIntegrand (fun x i=>A i x) B φ
  have QC : ContinuousOn Q Ω := continuousOn_finsetSum _ (fun i _=>
    ((AC i).fderiv_of_isOpen Ω.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const)
  have test (φ : SpaceModel→ℝ) (T : SmoothLocalTest Ω φ) : (∫ x,φ x*(Q x-S x))=0 := by
    have iA (i : Ix3) : Integrable (fun x=>A i x*(fderiv ℝ φ x) (endUnitAxis i)) volume := by
      convert (T.directional (endUnitAxis i)).integrable_mul
        ((AC i).continuousOn.locallyIntegrableOn (μ:=volume) Ω.isOpen.measurableSet) using 1
      funext x
      rw [mul_comm]
      rfl
    have integrableTest (B : SpaceModel→ℝ) (BC : ContinuousOn B Ω) : Integrable (W B φ) volume := by
      have b := T.integrable_mul (BC.locallyIntegrableOn (μ:=volume) Ω.isOpen.measurableSet)
      have a := integrable_finsetSum (Finset.univ : Finset Ix3) (fun i _=>iA i)
      unfold W stationaryGraphWeakIntegrand
      exact a.add (by simpa only [mul_comm] using b)
    have Qtest : (∫ x,W Q φ x)=0 :=
      actualGraph_written_nonstationary_source_is_same_appendix_test Ω A Q AC QC
        (fun _ _=>rfl) φ T.1 T.2.1 T.2.2
    have Stest : (∫ x,W S φ x)=0 := weak φ T
    have split : (fun x=>φ x*(Q x-S x))=(fun x=>W Q φ x-W S φ x) := by
      funext x
      unfold W stationaryGraphWeakIntegrand
      ring
    rw [split,integral_sub (integrableTest Q QC) (integrableTest S SC),Qtest,Stest,sub_self]
  have residual := (QC.sub SC).locallyIntegrableOn (μ:=volume) Ω.isOpen.measurableSet
  have ae : ∀ᵐ x ∂(volume : Measure SpaceModel),x∈Ω→Q x-S x=0 :=
    Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero residual (fun φ C K S₀=>by
      simpa only [smul_eq_mul] using test φ ⟨C,K,S₀⟩)
  have eq : (fun x=>Q x-S x)=ᵐ[(volume : Measure SpaceModel).restrict Ω] (fun _=>0) :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr ae
  intro x X
  exact sub_eq_zero.mp (MeasureTheory.Measure.eqOn_open_of_ae_eq eq Ω.isOpen (QC.sub SC) continuousOn_const X)

set_option maxHeartbeats 2500000 in
/-- The actual C² tilted height satisfies the physical full-jet
equation with its own second derivatives and its same time
source. The sign of that source is retained. -/
theorem actualGraph_true_C2_tilted_weak_limit_pays_the_same_classical_nonstationary_full_jet_equation
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (Oo : IsOpen O)
    (u : SpaceModel→ℝ) (uc : ContDiffOn ℝ 2 u Ω)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (fC : ∀ i,ContDiffOn ℝ 1 (F i) O) (gC : ContinuousOn G O)
    (inO : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) φ x)=0) :
    ∀ x∈Ω,actualGraphTiltedWrittenJetResidual F G (actualGraphFullJetDisplay u x)
      (graphCoreHessian u x)=0 := by
  let J := actualGraphFullJetDisplay u
  have JC := actualGraph_true_jet_C1_of_original_C2 Ω u uc
  have cls := actualGraph_written_nonstationary_weak_current_reads_its_own_continuous_pointwise_divergence
    Ω (fun i=>F i∘J) (G∘J) (fun i=>(fC i).comp JC inO) (gC.comp JC.continuousOn inO) weak
  intro x X
  have h := uc.contDiffAt (Ω.isOpen.mem_nhds X)
  have uD := h.differentiableAt (by norm_num)
  have uDD := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation F G u x uD uDD
    (fun i=>((fC i).contDiffAt (Oo.mem_nhds (inO X))).differentiableAt (by simp))]
  exact sub_eq_zero.mpr (cls x X)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_written_nonstationary_weak_current_reads_its_own_continuous_pointwise_divergence
#print axioms EMClassification.Tod4.actualGraph_true_C2_tilted_weak_limit_pays_the_same_classical_nonstationary_full_jet_equation
