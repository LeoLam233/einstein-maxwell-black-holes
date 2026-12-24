import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2
import TOD4_GRAPH_ACTUAL_NATIVE_MULTILINEAR_PRICE_FROM_CARTESIAN_WORDS_R4
import integration_tod3.RestActualExteriorSphericalStokes

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

theorem c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet
    (O:Set V)(Oo:IsOpen O)(f:V→ℝ)(fs:ContDiffOn ℝ ∞ f O)
    (x:V)(hx:x∈O)(I:List Ix3):
    |actualGraphIteratedAxisDerivative I f x|≤‖iteratedFDeriv ℝ I.length f x‖:=by
  let e:Fin I.length→Ix3:=I.get
  have w:=actualOuter_actual_cartesian_word_reads_multilinear_jet O Oo f fs I.length e x hx
  rw [show List.ofFn e=I from List.ofFn_get I] at w
  have ax(i:Ix3):‖endUnitAxis i‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  rw [←w,←Real.norm_eq_abs]
  simpa only [ax,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ I.length f x).le_opNorm (fun j=>endUnitAxis (e j))

/-- Only the empty word sees the height origin.  Subsequent derivatives
see the unchanged two physical functions and their numerical scales. -/
theorem c30rTod5_the_true_cartesian_derivatives_of_a_scaled_difference_keep_only_the_original_two_graph_jets
    (O:Set V)(Oo:IsOpen O)(f g:V→ℝ)(fs:ContDiffOn ℝ ∞ f O)(gs:ContDiffOn ℝ ∞ g O)
    (a c b:ℝ)(I:List Ix3):
    EqOn (actualGraphIteratedAxisDerivative I (fun x=>a*f x+b-c*g x))
      (fun x=>a*actualGraphIteratedAxisDerivative I f x+(if I=[] then b else 0)-
        c*actualGraphIteratedAxisDerivative I g x) O:=by
  induction I with
  | nil => intro x hx; rfl
  | cons i I ih =>
    intro x hx
    let fI:=actualGraphIteratedAxisDerivative I f
    let gI:=actualGraphIteratedAxisDerivative I g
    have df:DifferentiableAt ℝ fI x:=
      ((actualGraph_same_smooth_height_words_regular O Oo f fs I).contDiffAt (Oo.mem_nhds hx)).differentiableAt (by simp)
    have dg:DifferentiableAt ℝ gI x:=
      ((actualGraph_same_smooth_height_words_regular O Oo g gs I).contDiffAt (Oo.mem_nhds hx)).differentiableAt (by simp)
    have e:actualGraphIteratedAxisDerivative I (fun x=>a*f x+b-c*g x)=ᶠ[𝓝 x]
        (fun x=>a*fI x+(if I=[] then b else 0)-c*gI x):=(Oo.eventually_mem hx).mono (fun y hy=>ih hy)
    have h:HasFDerivAt (fun y=>a*fI y+(if I=[] then b else 0)-c*gI y)
        (a • fderiv ℝ fI x - c • fderiv ℝ gI x) x:=
      (((df.hasFDerivAt.const_mul a).add_const _).sub (dg.hasFDerivAt.const_mul c))
    change fderiv ℝ _ x (endUnitAxis i)=a*fderiv ℝ fI x (endUnitAxis i)+
      (if i::I=[] then b else 0)-c*fderiv ℝ gI x (endUnitAxis i)
    have no:(i::I:List Ix3)≠[]:=by simp
    rw [if_neg no,e.fderiv_eq,h.fderiv]
    simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,add_zero]

/-- A decay exponent for the actual chart-scaled family is returned to
the unscaled original Cartesian derivatives, with one factor `r⁻¹`
for each spatial derivative.  This works for the height or its literal
Newton remainder, with no new harmonic chart or source. -/
theorem c30rTod5_the_actual_rough_or_Newton_height_on_the_same_affine_annuli_returns_its_every_order_cartesian_rate
    (v:V→ℝ)(S T p:ℝ)(ST:S≤T)(T1:1≤T)
    (vs:ContDiffOn ℝ ∞ v (restActualExteriorOpen S))
    (scaled:∀n:ℕ,∃C≥0,∀x:V,T<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y=>v (actualGraphOuterDilation x (‖x‖/4) y)) 0‖≤C*‖x‖^(-p)):
    ∀n:ℕ,∃C≥0,∀x:V,T<‖x‖→‖iteratedFDeriv ℝ n v x‖≤C*‖x‖^(-p-(n:ℝ)):=by
  intro n
  obtain ⟨C,C0,hC⟩:=scaled n
  refine ⟨(3:ℝ)^n*((4:ℝ)^n*C),by positivity,fun x hx=>?_⟩
  let O:=restActualExteriorOpen S
  have Oo:IsOpen O:=rest_actual_exterior_isOpen S
  have ox:x∈O:=ST.trans_lt hx
  let r:=‖x‖
  let ρ:=r/4
  have rp:0<r:=zero_lt_one.trans (T1.trans_lt hx)
  have pp:0<ρ:=div_pos rp (by norm_num)
  let P:=actualGraphOuterDilation x ρ
  have Po:ContDiff ℝ ∞ P:=contDiff_const.add (contDiff_id.const_smul _)
  let H:=P ⁻¹' O
  have Ho:IsOpen H:=Oo.preimage Po.continuous
  have p0:P 0=x:=by simp [P,actualGraphOuterDilation]
  have H0:(0:V)∈H:=by change P 0∈O;rw [p0];exact ox
  have hs:ContDiffOn ℝ ∞ (v∘P) H:=vs.comp Po.contDiffOn (fun _ h=>h)
  have scalar:ρ^n*((4:ℝ)^n*C*r^(-p-(n:ℝ)))=C*r^(-p):=by
    have e:ρ^n=r^n/(4:ℝ)^n:=by dsimp only [ρ];rw [div_pow]
    have rnn:r^(-(n:ℝ))=(r^n)⁻¹:=by rw [Real.rpow_neg rp.le,Real.rpow_natCast]
    rw [e,sub_eq_add_neg,Real.rpow_add rp,rnn]
    have f:(4:ℝ)^n≠0:=pow_ne_zero _ (by norm_num)
    have z:r^n≠0:=pow_ne_zero _ rp.ne'
    field_simp [f,z] <;> ring
  have words(I:List Ix3)(hl:I.length=n):
      |restTrueCartesianIterated I v x|≤(4:ℝ)^n*C*r^(-p-(n:ℝ)):=by
    rw [actualOuter_rest_original_cartesian_words_are_same_words]
    have wt:=actualGraph_outer_same_height_axis_words_scale x ρ 1 v O H Oo Ho (fun _ h=>h) vs I H0
    have rd:actualGraphOuterDilation x ρ 0=x:=p0
    have wt':actualGraphIteratedAxisDerivative I (v∘P) 0=ρ^n*actualGraphIteratedAxisDerivative I v x:=by
      simpa only [one_mul,hl,rd,Function.comp_def,P] using wt
    have ww:=c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet H Ho (v∘P) hs 0 H0 I
    rw [hl,wt',abs_mul,abs_of_nonneg (pow_nonneg pp.le _)] at ww
    exact le_of_mul_le_mul_left (a:=ρ^n) ((ww.trans (hC x hx)).trans_eq scalar.symm) (pow_pos pp _)
  have final:=actualOuter_native_iterated_jet_norm_from_original_cartesian_words O Oo v vs n x ox
    ((4:ℝ)^n*C*r^(-p-(n:ℝ))) (by positivity) words
  exact final.trans_eq (by ring)

#print axioms c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet
#print axioms c30rTod5_the_true_cartesian_derivatives_of_a_scaled_difference_keep_only_the_original_two_graph_jets
#print axioms c30rTod5_the_actual_rough_or_Newton_height_on_the_same_affine_annuli_returns_its_every_order_cartesian_rate
end
end EMClassification.Tod4
