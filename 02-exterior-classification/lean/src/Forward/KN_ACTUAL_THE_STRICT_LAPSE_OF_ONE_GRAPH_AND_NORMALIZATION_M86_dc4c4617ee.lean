import TOD4_MAXIMAL_GRAPH_SYMBOL_R8
import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_NULL_HORIZON_ORBIT_PRODUCES_A_TRUE_VANISHING_KILLING_NORM_SEQUENCE_ON_EVERY_PHYSICAL_SECTION_M48
import TOD2_FORWARD_KN_ACTUAL_THE_UNSCALED_ADM_HARMONIC_ERNST_SCALAR_IS_THE_ORIGINAL_PHYSICAL_KILLING_SQUARE_BOTH_REAL_POTENTIALS_AND_TWIST_ON_THE_SA_H8AF3E9D353_M73
import integration_tod3.RecoveryActualGlobalSectionProductReadsNativeClockOrbitAndLapseAtEveryPoint
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
theorem kn_actual_a_single_original_unit_timelike_normal_bounds_the_negative_stationary_square_by_its_own_measured_lapse_square
    (g:MetricField M) (hg:LorentzSignature g) (x:M) (n v:TVec x) (hn:g x n n= -1):
    -(g x v n)^2≤g x v v:=by
  let a:=g x v n
  let w:=v+a • n
  have sy:g x n v=g x v n:=by
    obtain ⟨L,hL⟩:=hg x
    rw [hL,hL,mul_comm (L n 0)]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  have o:g x w n=0:=by
    change g x (v+a • n) n=0
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,hn]
    change a+a*(-1)=0;ring
  have good:0≤g x w w:=by
    by_cases z:w=0
    · rw [z];simp
    · exact (actualTimelikeOrthogonalPositive g hg x n w (by rw [hn];norm_num) o z).le
  have price:g x w w=g x v v+a^2:=by
    change g x (v+a • n) (v+a • n)=_
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,hn,sy,a]
    ring
  rw [price] at good
  linarith only [good]

theorem kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (unit:∀q,H.g (σ q).val (n q) (n q)= -1)
    (lapse:∀q, -(H.g (σ q).val (D.a⁻¹ • H.T (σ q).val) (n q))∈Ioo (0:ℝ) 1):
    ∀x∈H.outside,
      let f:= -(D.a⁻¹^2*H.g x (H.T x) (H.T x))
      let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
      0<1-f ∧ 0<U.re ∧
      (∀l∈Icc (0:ℝ) 1,0<1-l*f) ∧
      (∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U)):=by
  intro x hx f U
  let z:H.actualOutsideOpen:=⟨x,hx⟩
  let q:=H.actualOrbitProjection z
  let y: M:=(σ q).val
  let v:TVec y:=D.a⁻¹ • H.T y
  let t:=(D.product.symm z).1-(D.product.symm (σ q)).1
  have xy:H.flow.eval t y=x:=actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time H D σ sect z
  have k:H.g x (H.T x) (H.T x)=H.g y (H.T y) (H.T y):=by
    rw [←xy];exact kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative H y t
  have drop:=kn_actual_a_single_original_unit_timelike_normal_bounds_the_negative_stationary_square_by_its_own_measured_lapse_square H.g H.lorentz y (n q) v (unit q)
  have span: H.g y v v=D.a⁻¹^2 * H.g y (H.T y) (H.T y):=by
    change H.g y (D.a⁻¹ • H.T y) (D.a⁻¹ • H.T y)=_
    rw [(H.g y (D.a⁻¹ • H.T y)).map_smul,(H.g y).map_smul]
    change D.a⁻¹*(D.a⁻¹*H.g y (H.T y) (H.T y))=_
    ring
  have lo:=lapse q
  change 0< -(H.g y v (n q)) ∧ -(H.g y v (n q))<1 at lo
  have strict:0<1-f:=by
    change 0<1- -(D.a⁻¹^2*H.g x (H.T x) (H.T x))
    rw [k,←span]
    nlinarith only [drop,lo.1,lo.2,mul_pos (sub_pos.mpr lo.2) (by linarith only [lo.1] : 0<1+ -(H.g y v (n q)))]
  have twice:(2:ℂ)*U=1-knActualRawPhysicalMarkedErnst H D x:=by change 2*((1-knActualRawPhysicalMarkedErnst H D x)/2)=_;ring
  have re:=congrArg Complex.re twice
  have eqe:(knActualRawPhysicalMarkedErnst H D x).re=f-(D.a⁻¹*D.electric x)^2-(D.a⁻¹*D.magnetic x)^2:=by
    have rpart (r i:ℝ):((r:ℂ)+Complex.I*(i:ℂ)).re=r:=by simp [Complex.mul_re]
    exact rpart _ _
  have up:0<U.re:=by
    have twore (z:ℂ):(2*z).re=(2:ℝ)*z.re:=by norm_num [Complex.mul_re]
    rw [twore,Complex.sub_re,Complex.one_re,eqe] at re
    nlinarith only [re,strict,sq_nonneg (D.a⁻¹*D.electric x),sq_nonneg (D.a⁻¹*D.magnetic x)]
  refine ⟨strict,up,?_,?_⟩
  · intro l hl
    by_cases non:f≤0
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hl.1 non]
    · have lf:l*f≤f:=mul_le_of_le_one_left (le_of_not_ge non) hl.2
      linarith only [lf,strict]
  · intro s hs
    apply Complex.normSq_pos.mpr
    intro zero
    have rz:=congrArg Complex.re zero
    simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,sub_zero,zero_mul,Complex.zero_re] at rz
    by_cases s1:s=1
    · rw [s1] at rz;linarith only [rz]
    · have good:0<(1-s)*U.re:=mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 s1)) up
      linarith only [rz,hs.1,good]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC
