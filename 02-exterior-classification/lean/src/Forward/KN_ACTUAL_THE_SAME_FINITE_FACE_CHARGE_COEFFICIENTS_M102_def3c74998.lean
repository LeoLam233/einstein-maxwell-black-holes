import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_OWNS_SMOOTH_FIXED_SIGN_MAXWELL_AND_KOMAR_COVECTORS_AND_IDENTIFIES_THE_TRUE_ERNST_PRIMITIVE_DERIVATIVES_ON_ITS_OWN_SIDE_M100
import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_NEIGHBORHOOD_OF_ALL_TRUE_HORIZON_EVENTS_WITH_NONNEGATIVE_STATIONARY_SQUARE_HAS_UNIFORM_ERGOSURFACE_SAFE_ERNST__H9C7A4A6B7F_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def knActualSmoothFiniteFaceUntransformedU (α f e b t:ℝ):ℂ:=
  ((1-f+(α*e)^2+(α*b)^2)/2:ℝ)+Complex.I*((-(α^2*t)/2:ℝ):ℂ)

def knActualSmoothFiniteFaceCharge (α e b:ℝ):ℂ:=(α*e:ℝ)+Complex.I*((α*b:ℝ):ℂ)

theorem kn_actual_a_single_original_potential_extension_gives_both_uniform_projective_denominators_and_the_same_smooth_phased_charge_and_mass_reciprocal_without_any_data_on_the_opposite_side
    (W:Set E) (p:E) (op:IsOpen W) (hp:p∈W) (α:ℝ) (c:ℂ) (f e b t:E→ℝ)
    (fs:ContDiffOn ℝ ∞ f W) (es:ContDiffOn ℝ ∞ e W) (bs:ContDiffOn ℝ ∞ b W)
    (ts:ContDiffOn ℝ ∞ t W) (f0:f p≤0):
    let U:=fun x=>knActualSmoothFiniteFaceUntransformedU α (f x) (e x) (b x) (t x)
    let Φ:=fun x=>c*knActualSmoothFiniteFaceCharge α (e x) (b x)
    ∃V:Set E,IsOpen V ∧ p∈V ∧ V⊆W ∧ (∀x∈V,(1/2:ℝ)<1-f x ∧ 1/4<(U x).re ∧ U x≠0) ∧
      ContDiffOn ℝ ∞ U V ∧ ContDiffOn ℝ ∞ Φ V ∧
      ContDiffOn ℝ ∞ (fun x=>Φ x/U x) V ∧ ContDiffOn ℝ ∞ (fun x=>2*Complex.normSq (U x)/(1-f x)) V:=by
  intro U Φ
  let V:=W∩f ⁻¹' Iio (1/2:ℝ)
  have oV:IsOpen V:=fs.continuousOn.isOpen_inter_preimage op isOpen_Iio
  have sub:V⊆W:=inter_subset_left
  have us:ContDiffOn ℝ ∞ U W:=by
    have r:ContDiffOn ℝ ∞ (fun x=>(1-f x+(α*e x)^2+(α*b x)^2)/2) W:=
      ((((contDiffOn_const.sub fs).add ((contDiffOn_const.mul es).pow 2)).add ((contDiffOn_const.mul bs).pow 2)).div_const 2)
    have i:ContDiffOn ℝ ∞ (fun x=> -(α^2*t x)/2) W:=((contDiffOn_const.mul ts).neg).div_const 2
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn r).add (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn i))
  have qs:ContDiffOn ℝ ∞ Φ W:=contDiffOn_const.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul es)).add
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul bs))))
  have good(x:E) (hx:x∈V): (1/2:ℝ)<1-f x ∧ 1/4<(U x).re ∧ U x≠0:=by
    have fx:f x<1/2:=hx.2
    have re:(U x).re=(1-f x+(α*e x)^2+(α*b x)^2)/2:=by
      change ((((1-f x+(α*e x)^2+(α*b x)^2)/2:ℝ):ℂ)+Complex.I*((-(α^2*t x)/2:ℝ):ℂ)).re=_
      rw [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im]
      ring
    have pos:1/4<(U x).re:=by rw [re];nlinarith [sq_nonneg (α*e x),sq_nonneg (α*b x)]
    refine ⟨by linarith,pos,?_⟩
    intro zero
    rw [zero,Complex.zero_re] at pos
    norm_num at pos
  have rv:=Complex.reCLM.contDiff.comp_contDiffOn us
  have iv:=Complex.imCLM.contDiff.comp_contDiffOn us
  have ns:ContDiffOn ℝ ∞ (fun x=>Complex.normSq (U x)) W:=by
    simp only [Complex.normSq_apply]
    exact (rv.mul rv).add (iv.mul iv)
  refine ⟨V,oV,⟨hp,by change f p<1/2;linarith⟩,sub,good,us.mono sub,qs.mono sub,
    ?_,?_⟩
  · apply ((qs.mono sub).mul ((us.mono sub).inv (fun x hx=>(good x hx).2.2))).congr
    exact fun x _=>div_eq_mul_inv _ _
  · exact (contDiffOn_const.mul (ns.mono sub)).div ((contDiffOn_const.sub fs).mono sub)
      (fun x hx=>ne_of_gt (by linarith only [(good x hx).1]))

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_two_face_polynomials_agree_coefficient_by_coefficient_with_the_original_physical_ADM_Ernst_denominator_and_Coulomb_potential_using_the_true_clock_square_and_not_a_second_choice_of_mass
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (x:M):
    let α:=D.a⁻¹
    let f:=-(α^2*H.g x (H.T x) (H.T x))
    knActualSmoothFiniteFaceUntransformedU α f (D.electric x) (D.magnetic x) (D.twist x)=
      (1-knActualRawPhysicalMarkedErnst H D x)/2 ∧
    knActualSmoothFiniteFaceCharge α (D.electric x) (D.magnetic x)=knActualOriginalCoulombPotentialAt H D x:=by
  intro α f
  constructor
  · change (((1-f+(α*D.electric x)^2+(α*D.magnetic x)^2)/2:ℝ):ℂ)+Complex.I*((-(α^2*D.twist x)/2:ℝ):ℂ)=
      (1-((((f-(α*D.electric x)^2-(α*D.magnetic x)^2):ℝ):ℂ)+Complex.I*((α^2*D.twist x:ℝ):ℂ)))/2
    push_cast
    ring
  · apply Complex.ext <;> simp [knActualSmoothFiniteFaceCharge,knActualOriginalCoulombPotentialAt,α,Complex.mul_re,Complex.mul_im]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_original_potential_extension_gives_both_uniform_projective_denominators_and_the_same_smooth_phased_charge_and_mass_reciprocal_without_any_data_on_the_opposite_side
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_face_polynomials_agree_coefficient_by_coefficient_with_the_original_physical_ADM_Ernst_denominator_and_Coulomb_potential_using_the_true_clock_square_and_not_a_second_choice_of_mass
