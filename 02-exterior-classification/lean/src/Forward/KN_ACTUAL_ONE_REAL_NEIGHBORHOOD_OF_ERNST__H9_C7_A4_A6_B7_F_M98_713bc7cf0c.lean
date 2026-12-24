import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_COMPLEX_KILLING_CHARGE_RELATION_DESCENDS_TO_THE_GENUINE_REAL_FARADAY_AND_ITS_ACTUAL_ORIENTED_DUAL_ON_ALL_ORIGINAL_TANGENT_VECTORS_M95
import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_STATIONARY_BARRIER_R3
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_Ernst_norm_and_its_two_charge_quotients_have_a_uniform_real_denominator_budget_from_the_original_stationary_norm_alone
    (U Φ:ℂ) (f δ:ℝ) (dpos:0<δ) (gap:δ≤1-f)
    (mass:2*U.re=1-f+Complex.normSq Φ):
    0<Complex.normSq U ∧ δ+Complex.normSq Φ≤2*U.re ∧
      (1:ℝ)/Complex.normSq U≤4/δ^2 ∧ Complex.normSq Φ/Complex.normSq U≤1/δ ∧
      (Complex.normSq Φ)^2/Complex.normSq U≤4:=by
  let q:=Complex.normSq Φ
  let u:=Complex.normSq U
  have q0:0≤q:=Complex.normSq_nonneg _
  have g:δ+q≤2*U.re:=by linarith only [mass,gap]
  have ur:0<U.re:=by linarith only [g,dpos,q0]
  have u0:0<u:=Complex.normSq_pos.mpr (fun z=>by rw [z] at ur;exact (lt_irrefl 0) ur)
  have square:((δ+q)*(δ+q))≤(2*U.re)*(2*U.re):=mul_self_le_mul_self (add_nonneg dpos.le q0) g
  have d:u=U.re*U.re+U.im*U.im:=Complex.normSq_apply U
  have bound:(δ+q)^2≤4*u:=by nlinarith only [square,d,sq_nonneg U.im]
  have d2:0<δ^2:=sq_pos_of_pos dpos
  refine ⟨u0,g,?_,?_,?_⟩
  · apply (div_le_div_iff₀ u0 d2).2
    nlinarith only [bound,mul_nonneg dpos.le q0,sq_nonneg q]
  · apply (div_le_div_iff₀ u0 dpos).2
    nlinarith only [bound,sq_nonneg (δ-q)]
  · apply (div_le_iff₀ u0).2
    nlinarith only [bound,mul_nonneg dpos.le q0,sq_nonneg δ]

theorem kn_actual_the_original_physical_ordinary_horizon_and_all_other_nonnegative_stationary_square_events_share_one_true_open_neighborhood_with_uniform_projective_denominator_and_both_charge_quotient_prices
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ):
    let Y:=fun x=>H.g x (H.T x) (H.T x)
    let α:=D.a⁻¹
    let f:=fun x=> -(α^2*Y x)
    let U:=fun x=>(1-knActualRawPhysicalMarkedErnst H D x)/2
    let Φ:=knActualOriginalCoulombPotentialAt H D
    ∃W:Set M,IsOpen W ∧ {p:M|0≤Y p}⊆W ∧
      ∀x∈W,1/2<1-f x ∧ 0<Complex.normSq (U x) ∧
        (1:ℝ)/Complex.normSq (U x)≤16 ∧ Complex.normSq (Φ x)/Complex.normSq (U x)≤2 ∧
        (Complex.normSq (Φ x))^2/Complex.normSq (U x)≤4:=by
  intro Y α f U Φ
  let W:Set M:= {x:M|(1/2:ℝ)<1+α^2*Y x}
  have yc:Continuous Y:=H.actual_stationary_square_continuous
  have op:IsOpen W:=isOpen_lt continuous_const (continuous_const.add (continuous_const.mul yc))
  refine ⟨W,op,?_,?_⟩
  · intro x hx
    change (1/2:ℝ)<1+α^2*Y x
    exact lt_of_lt_of_le (by norm_num : (1/2:ℝ)<1) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hx))
  · intro x hx
    have gap:(1/2:ℝ)<1-f x:=by simpa only [W,Set.mem_ofPred_eq,f,sub_neg_eq_add] using hx
    have twice:(2:ℂ)*U x=1-knActualRawPhysicalMarkedErnst H D x:=by change 2*((1-knActualRawPhysicalMarkedErnst H D x)/2)=_;ring
    have re:=congrArg Complex.re twice
    have twore(z:ℂ):(2*z).re=(2:ℝ)*z.re:=by norm_num [Complex.mul_re]
    have ep:(knActualRawPhysicalMarkedErnst H D x).re=f x-(α*D.electric x)^2-(α*D.magnetic x)^2:=by
      have rpart (r i:ℝ):((r:ℂ)+Complex.I*(i:ℂ)).re=r:=by simp [Complex.mul_re]
      exact rpart _ _
    rw [twore,Complex.sub_re,Complex.one_re,ep] at re
    have q:Complex.normSq (Φ x)=(α*D.electric x)^2+(α*D.magnetic x)^2:=by rw [Complex.normSq_apply];change (α*D.electric x)*(α*D.electric x)+(α*D.magnetic x)*(α*D.magnetic x)=_;ring
    have mass:2*(U x).re=1-f x+Complex.normSq (Φ x):=by rw [q];linarith only [re]
    obtain ⟨pos,_,d,c0,c1⟩:=kn_actual_the_Ernst_norm_and_its_two_charge_quotients_have_a_uniform_real_denominator_budget_from_the_original_stationary_norm_alone (U x) (Φ x) (f x) (1/2) (by norm_num) gap.le mass
    norm_num at d c0
    exact ⟨gap,pos,by simpa only [one_div] using d,c0,c1⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_physical_ordinary_horizon_and_all_other_nonnegative_stationary_square_events_share_one_true_open_neighborhood_with_uniform_projective_denominator_and_both_charge_quotient_prices
