import TOD2_FORWARD_KN_ACTUAL_THE_SAME_FINITE_FACE_EXTENSIONS_OF_THE_TRUE_TWO_CHARGE_POTENTIALS_AND_TWIST_PAY_A_UNIFORM_NONZERO_ERNST_DENOMINATOR_AND_SMOOTH_PHASED_CHARGE_COEFFICIENTS_M102
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteLapseAndGenuineErnstDenominatorProduceTheActualSwitchAcrossItsOriginalFaceR2

/-! Use the true four-dimensional finite signed room before restricting
to its actual smooth graph.  The same original three scalar extensions
and the same Killing square pay all quotients on an open graph room.
The angular foot need not exist as an event in the original spacetime. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 Recovery ChartCovariance SpinClifford RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_original_signed_finite_spacetime_clock_and_its_actual_three_potentials_supply_the_same_projective_denominators_on_the_true_spatial_graph
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (O₄:Set SpaceTimeModel) (o₄:IsOpen O₄) (O P:Set SpaceModel) (o:IsOpen O)
    (p:SpaceModel) (hp:p∈O)
    (Z:SpaceModel→SpaceTimeModel) (zs:ContDiffOn ℝ ∞ Z O) (into:MapsTo Z O O₄)
    (G:SpaceTimeModel→ChartBilinear) (V:SpaceTimeModel→SpaceTimeModel)
    (e b ψ:SpaceTimeModel→ℝ)
    (gs:ContDiffOn ℝ ∞ G O₄) (vs:ContDiffOn ℝ ∞ V O₄)
    (es:ContDiffOn ℝ ∞ e O₄) (bs:ContDiffOn ℝ ∞ b O₄) (ts:ContDiffOn ℝ ∞ ψ O₄)
    (foot:0≤G (Z p) (V (Z p)) (V (Z p))) (θ:ℝ)
    (X:SpaceModel→M)
    (old:∀y∈O∩P,
      G (Z y) (V (Z y)) (V (Z y))=H.g (X y) (H.T (X y)) (H.T (X y)) ∧
      e (Z y)=D.electric (X y) ∧ b (Z y)=D.magnetic (X y) ∧ ψ (Z y)=D.twist (X y)) :
    let α:=D.a⁻¹
    let f:=fun v=> -(α^2*G v (V v) (V v))
    let U:=fun y=>knActualSmoothFiniteFaceUntransformedU α (f (Z y)) (e (Z y)) (b (Z y)) (ψ (Z y))
    let Φ:=fun y=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge α (e (Z y)) (b (Z y))
    let T:=fun y=>α • V (Z y)
    let q:=fun y=>1+G (Z y) (T y) (T y)
    ∃ W:Set SpaceModel,IsOpen W ∧ p∈W ∧ W⊆O ∧
      (∀y∈W,(1/2:ℝ)<q y ∧ (1/4:ℝ)<(U y).re ∧ U y≠0) ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ Φ W ∧
      ContDiffOn ℝ ∞ (fun y=>Φ y/U y) W ∧
      ContDiffOn ℝ ∞ (fun y=>2*Complex.normSq (U y)/q y) W ∧
      (∀y∈W∩P,U y=(1-knActualRawPhysicalMarkedErnst H D (X y))/2 ∧
        Φ y=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D (X y)) := by
  intro α f U Φ T q
  have fs:ContDiffOn ℝ ∞ f O₄ := (contDiffOn_const.mul ((gs.clm_apply vs).clm_apply vs)).neg
  have f0:f (Z p)≤0 := neg_nonpos.mpr (mul_nonneg (sq_nonneg α) foot)
  obtain ⟨W₄,wo₄,wp₄,ws₄,good,us,qs,ratio,ma⟩ :=
    kn_actual_a_single_original_potential_extension_gives_both_uniform_projective_denominators_and_the_same_smooth_phased_charge_and_mass_reciprocal_without_any_data_on_the_opposite_side
      O₄ (Z p) o₄ (into hp) α (Complex.mk (Real.cos θ) (Real.sin θ)) f e b ψ fs es bs ts f0
  let W := O∩Z ⁻¹' W₄
  have wo : IsOpen W := zs.continuousOn.isOpen_inter_preimage o wo₄
  have ws : W⊆O := inter_subset_left
  have map : MapsTo Z W W₄ := fun _ h=>h.2
  have qeq (y:SpaceModel) : q y=1-f (Z y) := by
    change 1+G (Z y) (α • V (Z y)) (α • V (Z y))=1- -(α^2*G (Z y) (V (Z y)) (V (Z y)))
    simp only [map_smul,_root_.smul_apply,smul_eq_mul] <;> ring
  refine ⟨W,wo,⟨hp,wp₄⟩,ws,?_,us.comp (zs.mono ws) map,qs.comp (zs.mono ws) map,
    ratio.comp (zs.mono ws) map,?_,?_⟩
  · intro y hy
    rw [qeq]
    exact good (Z y) (map hy)
  · exact (ma.comp (zs.mono ws) map).congr (fun y _=>by
      change 2*Complex.normSq (U y)/q y=2*Complex.normSq (U y)/(1-f (Z y))
      rw [qeq])
  · intro y hy
    obtain ⟨gn,ev,bv,tv⟩ := old y ⟨ws hy.1,hy.2⟩
    have form := kn_actual_the_two_face_polynomials_agree_coefficient_by_coefficient_with_the_original_physical_ADM_Ernst_denominator_and_Coulomb_potential_using_the_true_clock_square_and_not_a_second_choice_of_mass H D (X y)
    constructor
    · change knActualSmoothFiniteFaceUntransformedU α (-(α^2*G (Z y) (V (Z y)) (V (Z y)))) (e (Z y)) (b (Z y)) (ψ (Z y))=_
      rw [gn,ev,bv,tv]
      exact form.1
    · change Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge α (e (Z y)) (b (Z y))=_
      rw [ev,bv]
      exact congrArg (fun z:ℂ=>Complex.mk (Real.cos θ) (Real.sin θ)*z) form.2

#print axioms the_original_signed_finite_spacetime_clock_and_its_actual_three_potentials_supply_the_same_projective_denominators_on_the_true_spatial_graph
end
end EMClassification.Tod3.C30RSeatFlux
