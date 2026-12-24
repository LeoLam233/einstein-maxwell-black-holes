import TOD4_TOD5_GRAPH_ACTUAL_ONE_TRUE_C1_WEAK_LIMIT_PAYS_ITS_OWN_COMPACT_ADMISSIBLE_CHORDS_AND_LOCAL_C2_BOOTSTRAP_R5
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_SMOOTH_TILTED_FLUX_AND_TIME_SOURCE_RECOVER_THEIR_ORIGINAL_POINTWISE_LAW_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_BOOTSTRAP_BASE_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 5500000 in
/-- Bootstrap the actual tilted C¹ weak limit of the real maximal
graphs. Only the leading physical positive price and smooth
original flux/source are used on its admissible jet chamber.
The output is the very same height, with the classical
nonstationary equation on the entire prescribed open chart. -/
theorem actualGraph_same_admissible_C1_weak_tilted_limit_is_smooth_and_keeps_the_actual_classical_equation
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (Oo : IsOpen O)
    (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ 1 u Ω)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (fC : ∀ i,ContDiffOn ℝ ∞ (F i) O) (gC : ContDiffOn ℝ ∞ G O)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (ell : ℝ) (ell₀ : 0<ell)
    (E : ∀ a∈O,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F i) a (0,0,endUnitAxis j)*v j)*v i)
    (sym : ∀ a∈O,∀ i j,fderiv ℝ (F i) a (0,0,endUnitAxis j)=fderiv ℝ (F j) a (0,0,endUnitAxis i))
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) φ x)=0) :
    ContDiffOn ℝ ∞ u Ω∧∀ x∈Ω,actualGraphTiltedWrittenJetResidual F G (actualGraphFullJetDisplay u x)
      (graphCoreHessian u x)=0 := by
  have pos (a : ActualGraphFullJet) (A : a∈O) (q : Tangent) (q₀ : q≠0) :
      0<spinPhysicalQuadratic (fun i j=>fderiv ℝ (F i) a (0,0,endUnitAxis j)) q := by
    let v : SpaceModel := WithLp.toLp 2 q
    have v₀ : v≠0 := fun h=>q₀ (congrArg WithLp.ofLp h)
    apply (mul_pos ell₀ (sq_pos_of_pos (norm_pos_iff.mpr v₀))).trans_le
    refine (E a A v).trans_eq ?_
    unfold spinPhysicalQuadratic
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change fderiv ℝ (F i) a (0,0,endUnitAxis j)*q j*q i=
      fderiv ℝ (F i) a (0,0,endUnitAxis j)*q i*q j
    ring
  have patch (z : SpaceModel) (Z : z∈Ω) :
      ContDiffAt ℝ 2 u z∧ActualGraphLocalWordHolder u 2 z := by
    obtain ⟨α,α₀,α₁,ρ,ρ₀,C,C₀,_,U,HH⟩ :=
      actualGraph_same_C1_physical_weak_limit_has_its_own_C2_Holder_Hessian_near_each_admissible_original_jet
        Ω u uC z Z O Oo (J Z) F G (fun i=>(fC i).of_le (by simp)) (gC.of_le (by simp))
        ell ell₀ E sym pos weak
    exact ⟨U.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self ρ₀)),
      actualGraph_same_C2_Holder_Hessian_starts_true_word_bootstrap u z ρ α C ρ₀ α₀ α₁ C₀ U HH⟩
  have C₂ : ContDiffOn ℝ 2 u Ω := fun z Z=>(patch z Z).1.contDiffWithinAt
  have smooth : ContDiffOn ℝ ∞ u Ω :=
    actualGraph_original_quasilinear_smooth_with_same_weak_law Ω O Oo F G u C₂
      (fun z Z=>(patch z Z).2) J fC gC (fun x X=>sym _ (J X)) ell ell₀ (fun x X=>E _ (J X)) weak
  exact ⟨smooth,actualGraph_true_C2_tilted_weak_limit_pays_the_same_classical_nonstationary_full_jet_equation
    Ω O Oo u C₂ F G (fun i=>(fC i).of_le (by simp)) gC.continuousOn J weak⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_admissible_C1_weak_tilted_limit_is_smooth_and_keeps_the_actual_classical_equation
