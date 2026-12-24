import TOD4_GRAPH_ACTUAL_OUTER_UNIFORM_HEIGHT_FROM_PHYSICAL_ANNULUS_R3
import TOD4_GRAPH_ACTUAL_OUTER_TRUE_TRUNCATION_ENERGY_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Uniform heights for the same original graph on the varying
filling annulus. The shift price is the actual uniform logarithmic
Haar L² cost, and the nonnegative static flux cannot add a cost. -/
theorem actualOuter_same_maximal_weak_graph_gives_radius_independent_height
    (R R₀ B c K : ℝ) (R0 : 0<R) (R00 : 0<R₀) (B0 : 0<B) (c0 : 0<c) (K0 : 0≤K)
    (u : SpaceModel→ℝ) (L : NNReal)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B)
    (Diff : ∀ x∈ball (0:SpaceModel) (2*R),R₀<‖x‖→
      DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖≤(L:ℝ))
    (static : Set SpaceModel) (Sm : MeasurableSet static)
    (A : SpaceModel→(SpaceModel→L[ℝ]ℝ)→(SpaceModel→L[ℝ]ℝ)→ℝ)
    (pair : SpaceModel→ℝ) :
    let ann := {x : SpaceModel | R₀<‖x‖}∩ball (0:SpaceModel) (2*R)
    let w := actualOuterSignedHeightTruncation B u
    (∀ x∈ann,-A x 0 (fderiv ℝ w x)≤
      (K*actualOuterGraphShiftL2Majorant x)*‖fderiv ℝ w x‖)→
    (∀ x∈ann,B < |u x|→c*‖fderiv ℝ u x‖^2≤
      A x (fderiv ℝ u x) (fderiv ℝ u x)-A x 0 (fderiv ℝ u x))→
    (∀ x∈ann,pair x=if B < |u x| then A x (fderiv ℝ u x) (fderiv ℝ w x) else 0)→
    (∀ x∈static,0≤pair x)→IntegrableOn pair ann volume→
    IntegrableOn (fun x=>‖fderiv ℝ w x‖^2) ann volume→
    (∫ x in ann,pair x)+(∫ x in static,pair x)=0→
    ∀ x∈ball (0:SpaceModel) (2*R), R₀<‖x‖→|u x|≤
      B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
        ((L:ℝ)*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(K*Real.sqrt (128*Real.pi)/c)) := by
  intro ann w price secant read off Ipair Iw weak
  let f := actualOuterGraphShiftL2Majorant
  let G₀ := fun x=>K*f x
  let E := K*Real.sqrt (128*Real.pi)/c
  have E0 : 0≤E := by
    exact div_nonneg (mul_nonneg K0 (Real.sqrt_nonneg _)) c0.le
  have Ann : MeasurableSet ann := (isOpen_lt continuous_const continuous_norm).measurableSet.inter measurableSet_ball
  obtain ⟨FLp,Fbound⟩ := actualOuter_same_physical_logarithmic_shift_has_uniform_square_budget
  have IF : Integrable (fun x=>f x^2) (volume : Measure SpaceModel) :=
    (memLp_two_iff_integrable_sq FLp.aestronglyMeasurable).mp FLp
  have G0I : Integrable (fun x=>G₀ x^2) (volume : Measure SpaceModel) := by
    simpa only [G₀,mul_pow] using IF.const_mul (K^2)
  have J := actualOuterGraph_maximal_same_signed_truncation_uniform_energy
    ann static Ann Sm u B B0 A c c0 w rfl (fun x X=>(Diff x X.2 X.1).1)
    (fun x=>‖fderiv ℝ w x‖) G₀ (fun _=>rfl) price secant pair read off Ipair Iw G0I.integrableOn weak
  have Gprice : (∫ x in ann,G₀ x^2)≤K^2*(128*Real.pi) := by
    calc
      _≤∫ x,G₀ x^2 := setIntegral_le_integral G0I (Eventually.of_forall (fun _=>sq_nonneg _))
      _=K^2*∫ x,f x^2 := by simp only [G₀,mul_pow,integral_const_mul]
      _≤_ := mul_le_mul_of_nonneg_left Fbound (sq_nonneg _)
  have normE : E^2=K^2*(128*Real.pi)/c^2 := by
    unfold E
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have wt : (∫ x in ann,‖fderiv ℝ w x‖^2)≤E^2 :=
    J.trans ((div_le_div_of_nonneg_right Gprice (sq_nonneg _)).trans_eq normE.symm)
  exact actualOuterHeight_uniform_from_same_physical_annulus_clipped_energy
    R R₀ B E R0 R00 B0 E0 u L C S Diff Iw wt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_maximal_weak_graph_gives_radius_independent_height
