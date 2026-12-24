import TOD2_NORM_ACTUAL_RADIAL_TEST_WORD_PRICE_R3
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The actual smooth-center radial multiplier has a
continuous first derivative at the origin. We use the
physical identity u a′=profile′−a, which tends to zero,
rather than dividing a bound by u at the center. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4400000

theorem norm_actual_radial_vector_contDiff (Z δ:ℝ) (z0:0<Z) :
    ContDiff ℝ 1 (normActualRadialVector Z δ) := by
  let V := normActualRadialVector Z δ
  let A := normActualRadialCoefficient Z δ
  let S := normNullEuclideanSquare
  let F := fun t:ℝ=>δ/(2*Z^2)*(1+t/Z^2)^(-δ/2-1:ℝ)
  let T := fun t:ℝ=>F t-A t
  let I := ContinuousLinearMap.id ℝ NormPlane
  have Vd : Differentiable ℝ V := fun x=>(norm_actual_radial_vector_raw_divergence Z δ z0 x).1
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨Vd,continuous_iff_continuousAt.mpr fun x=>?_⟩
  have cS : Continuous S := by unfold S normNullEuclideanSquare;fun_prop
  have sq (x:NormPlane) : 0≤S x := by unfold S normNullEuclideanSquare;positivity
  have na (x:NormPlane) : ‖x‖^2≤S x := by
    unfold S normNullEuclideanSquare
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with q|q
    · rw [max_eq_right q,Real.norm_eq_abs,sq_abs];nlinarith only [sq_nonneg x.1]
    · rw [max_eq_left q,Real.norm_eq_abs,sq_abs];nlinarith only [sq_nonneg x.2]
  have Ac (t:ℝ) (t0:0≤t) : ContinuousAt A t := by
    rcases eq_or_lt_of_le t0 with ht|ht
    · subst t
      exact continuousAt_dslope_same.2
        ((norm_null_radial_profile_derivative (u:=0) (δ:=δ) z0 le_rfl).differentiableAt)
    · have e : A=ᶠ[𝓝 t] normNullRadialCoefficient Z δ := by
        filter_upwards [Ioi_mem_nhds ht] with y hy
        exact norm_actual_radial_coefficient_eq_offzero Z δ y (ne_of_gt hy)
      exact ((norm_null_radial_first_derivative_book (δ:=δ) z0 ht).1.continuousAt).congr e.symm
  have Fc (t:ℝ) (t0:0≤t) : ContinuousAt F t := by
    have q : 0<1+t/Z^2 := by positivity
    unfold F
    exact (((continuous_const.add (continuous_id.div_const (Z^2))).continuousAt.rpow_const
      (Or.inl q.ne')).const_mul _)
  have eqT : T 0=0 := by
    unfold T F A
    rw [norm_actual_radial_center_coefficient Z δ z0,zero_div,add_zero,Real.one_rpow,mul_one,sub_self]
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let O := fun x:NormPlane=>(x.1 • L₁+x.2 • L₂).smulRight x
  have OC : Continuous O := by
    unfold O
    let J := ContinuousLinearMap.smulRightL ℝ NormPlane NormPlane
    have row : Continuous (fun x:NormPlane=>x.1 • L₁+x.2 • L₂) :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have j := J.continuous.comp row
    exact j.clm_apply continuous_id
  have transport (y:NormPlane) (h:y≠0) :
      fderiv ℝ V y=(A (S y)) • I+(2*(T (S y)/S y)) • O y := by
    have hy : 0<S y := norm_radial_Euclidean_square_pos y h
    have a := (norm_null_radial_first_derivative_book (δ:=δ) z0 hy).2.2
    rw [←norm_actual_radial_coefficient_eq_offzero Z δ _ hy.ne'] at a
    have p : deriv (normNullRadialCoefficient Z δ) (S y)=T (S y)/S y :=
      (eq_div_iff hy.ne').2 ((mul_comm _ _).trans a)
    apply ContinuousLinearMap.ext
    intro w
    have j := norm_radial_actual_first_cartesian_read Z δ z0 y w h
    change fderiv ℝ V y w=A (S y) • w+
      (2*deriv (normNullRadialCoefficient Z δ) (S y)*normDot y w) • y at j
    rw [p] at j
    rw [j]
    have L₁a : (ContinuousLinearMap.fst ℝ ℝ ℝ) w=w.1 := rfl
    have L₂a : (ContinuousLinearMap.snd ℝ ℝ ℝ) w=w.2 := rfl
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,normDot,I,O,L₁,L₂,
      L₁a,L₂a]
    rw [smul_smul]
  by_cases h:x=0
  · subst x
    have center : fderiv ℝ V 0=A 0 • I := by
      unfold A
      rw [norm_actual_radial_center_coefficient Z δ z0]
      exact (norm_actual_radial_vector_hasFDerivAt_origin Z δ z0).fderiv
    let Q := fun y:NormPlane=>|A (S y)-A 0|+4*|T (S y)|
    have S₀ : S 0=0 := by simp [S,normNullEuclideanSquare]
    have hA : ContinuousAt (A∘S) (0:NormPlane) := (Ac 0 le_rfl).comp_of_eq cS.continuousAt S₀
    have hT : ContinuousAt (T∘S) (0:NormPlane) :=
      ((Fc 0 le_rfl).sub (Ac 0 le_rfl)).comp_of_eq cS.continuousAt S₀
    have qc : ContinuousAt Q 0 := (hA.sub continuousAt_const).abs.add (hT.abs.const_mul _)
    have qr : Q 0=0 := by simp [Q,S₀,eqT]
    have price (y:NormPlane) : ‖fderiv ℝ V y-fderiv ℝ V 0‖≤Q y := by
      by_cases e:y=0
      · rw [e,sub_self,norm_zero,qr]
      · have hy : 0<S y := norm_radial_Euclidean_square_pos y e
        apply ContinuousLinearMap.opNorm_le_bound _ (by unfold Q;positivity)
        intro w
        have D : ((fderiv ℝ V y-fderiv ℝ V 0) w)=
            (A (S y)-A 0) • w+(2*(T (S y)/S y)*normDot y w) • y := by
          rw [transport y e,center]
          have L₁a : (ContinuousLinearMap.fst ℝ ℝ ℝ) w=w.1 := rfl
          have L₂a : (ContinuousLinearMap.snd ℝ ℝ ℝ) w=w.2 := rfl
          simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply,smul_eq_mul,O,I,L₁,L₂,normDot,
            L₁a,L₂a]
          rw [sub_smul,smul_smul]
          abel
        rw [D]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
        have dy := norm_planeDot_sup_price y w
        have z : |2*(T (S y)/S y)*normDot y w| * ‖y‖≤4*|T (S y)| * ‖w‖ := by
          rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_div,abs_of_pos hy]
          have M := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left dy (by positivity : 0≤2*(|T (S y)|/S y))) (norm_nonneg y)
          have N := mul_le_mul_of_nonneg_left (na y) (by positivity : 0≤4*(|T (S y)|/S y)*‖w‖)
          calc
            _≤2*(|T (S y)|/S y)*(2*‖y‖*‖w‖)*‖y‖ := M
            _=(4*(|T (S y)|/S y)*‖w‖)*‖y‖^2 := by ring
            _≤(4*(|T (S y)|/S y)*‖w‖)*S y := N
            _=_ := by field_simp [hy.ne']
        exact (add_le_add le_rfl z).trans_eq (by unfold Q;ring)
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have lim := Metric.tendsto_nhds.mp qc.tendsto ε e
    filter_upwards [lim] with y hy
    rw [dist_eq_norm]
    refine (price y).trans_lt ?_
    rwa [Real.dist_eq,qr,sub_zero,abs_of_nonneg (by unfold Q;positivity)] at hy
  · have hx : 0<S x := norm_radial_Euclidean_square_pos x h
    have A₁ : ContinuousAt (A∘S) x := (Ac (S x) hx.le).comp cS.continuousAt
    have F₁ : ContinuousAt (F∘S) x := (Fc (S x) hx.le).comp cS.continuousAt
    have β : ContinuousAt (fun y=>2*(T (S y)/S y)) x :=
      ((F₁.sub A₁).div cS.continuousAt hx.ne').const_mul 2
    have B : ContinuousAt (fun y=>A (S y) • I+(2*(T (S y)/S y)) • O y) x :=
      (A₁.smul continuousAt_const).add (β.smul OC.continuousAt)
    have eq : (fun y=>A (S y) • I+(2*(T (S y)/S y)) • O y)=ᶠ[𝓝 x] fderiv ℝ V := by
      filter_upwards [continuous_id.continuousAt.eventually_ne h] with y hy
      exact (transport y hy).symm
    exact B.congr eq

end
end EMClassification
#print axioms EMClassification.norm_actual_radial_vector_contDiff
