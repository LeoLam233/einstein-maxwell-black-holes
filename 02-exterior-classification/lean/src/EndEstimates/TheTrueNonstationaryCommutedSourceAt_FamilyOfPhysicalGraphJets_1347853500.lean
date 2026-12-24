import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_JET_AFFINE_SOURCE_R2
import C30RTod6OneInteriorHolderHessianEstimateWorksForEveryActualMetricWithTheSameEllipticityReserveWithoutAPrescribedCoefficientLimit
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "J" => ActualGraphFullJet
local notation "Ex₀" => ActualGraphFullJetExpr
open ActualGraphFullJetExpr

/-- Quantitative smoothness is only required on the actual jets in the
spatial window. Separate open sets are used for qualitative smoothness. -/
private structure FamilyPriceMN {E:Type*}(U:Set V)(j:E→V→J)(O:E→Set J)(F:E→J→ℝ):Prop where
  smooth:∀e,ContDiffOn ℝ ∞ (F e) (O e)
  bound:∀n:ℕ,∃b≥0,∀e x,x∈U→‖iteratedFDeriv ℝ n (F e) (j e x)‖≤b

private inductive NativeTreeMN {E:Type*}(P:(E→J→ℝ)→Prop) : (E→Ex₀)→Prop where
 | coeff (F:E→J→ℝ)(price:P F):NativeTreeMN P (fun e=>.coeff (F e))
 | word (I:List Ix3):NativeTreeMN P (fun _=>.word I)
 | add {A B:E→Ex₀}(ha:NativeTreeMN P A)(hb:NativeTreeMN P B):
     NativeTreeMN P (fun e=>.add (A e) (B e))
 | mul {A B:E→Ex₀}(ha:NativeTreeMN P A)(hb:NativeTreeMN P B):
     NativeTreeMN P (fun e=>.mul (A e) (B e))

private theorem nativeSumMN {E:Type*}{P:(E→J→ℝ)→Prop}{A:Ix3→E→Ex₀}(a:∀i,NativeTreeMN P (A i)):
 NativeTreeMN P (fun e=>sumThree (fun i=>A i e)):=.add (a 0) (.add (a 1) (a 2))

private theorem nativeLowerStepMN {E:Type*}{P:(E→J→ℝ)→Prop}
 (part:∀F,P F→∀v:J,P (fun e=>jetPart (F e) v)) {F:E→J→ℝ}(h:P F)(k:Ix3):
 NativeTreeMN P (fun e=>firstLower k (F e)):=.add (.coeff _ (part F h _)) (.mul (.word [k]) (.coeff _ (part F h _)))

private theorem nativeLeadMN {E:Type*}{P:(E→J→ℝ)→Prop}
 (part:∀F,P F→∀v:J,P (fun e=>jetPart (F e) v)) {F:E→J→ℝ}(h:P F)(I:List Ix3):
 NativeTreeMN P (fun e=>leading (F e) I):=nativeSumMN (fun i=>.mul (.coeff _ (part F h _)) (.word (i::I)))

private theorem nativeDerivativeMN {E:Type*}{P:(E→J→ℝ)→Prop}
 (part:∀F,P F→∀v:J,P (fun e=>jetPart (F e) v)) {A:E→Ex₀}(a:NativeTreeMN P A)(i:Ix3):
 NativeTreeMN P (fun e=>(A e).derivative i):=by
  induction a with
  | coeff f h=>exact .add (nativeLeadMN part h [i]) (nativeLowerStepMN part h i)
  | word I=>exact .word (i::I)
  | add a b ia ib=>exact .add ia ib
  | mul a b ia ib=>exact .add (.mul ia b) (.mul a ib)

private theorem nativeLowerMN {E:Type*}{P:(E→J→ℝ)→Prop}
 (part:∀F,P F→∀v:J,P (fun e=>jetPart (F e) v))(zero:P (fun _ _=>0)) {F:E→J→ℝ}(h:P F)(I:List Ix3):
 NativeTreeMN P (fun e=>lower (F e) I):=by
  induction I with
  | nil=>exact .coeff _ zero
  | cons i I ih=>
    cases I with
    | nil=>exact nativeLowerStepMN part h i
    | cons j I=>
      exact .add (nativeDerivativeMN part ih i) (nativeSumMN (fun l=>.mul
        (nativeDerivativeMN part (.coeff _ (part F h (0,0,endUnitAxis l))) i) (.word (l::j::I))))

private theorem nativeCommutedSourceMN {E:Type*}{P:(E→J→ℝ)→Prop}
 (part:∀F,P F→∀v:J,P (fun e=>jetPart (F e) v))(const:∀b:ℝ,P (fun _ _=>b))
 (F:E→Ix3→J→ℝ)(G:E→J→ℝ)(fp:∀i,P (fun e=>F e i))(gp:P G)(I:List Ix3):
 NativeTreeMN P (fun e=>commutedAffineSource (F e) (G e) I):=by
  exact .add (.add (nativeLeadMN part gp I) (nativeLowerMN part (const 0) gp I))
    (.mul (.coeff _ (const (-1))) (nativeSumMN (fun i=>.add
      (nativeSumMN (fun l=>.mul (nativeDerivativeMN part (.coeff _ (part _ (fp i) (0,0,endUnitAxis l))) i) (.word (l::I))))
      (nativeDerivativeMN part (nativeLowerMN part (const 0) (fp i) I) i))))

private theorem evaluateNativeTreeMN {E:Type*}[Nonempty E]{P:(E→J→ℝ)→Prop}
 (u:E→V→ℝ)(U:Set V)(α:ℝ)(m:ℕ)
 (coeff:∀F,P F→∃c≥0,∀e,ActualGraphLocalScalarHolderBound U α c (F e∘actualGraphFullJetDisplay (u e)))
 (words:∀I:List Ix3,I.length≤m→∃c≥0,∀e,ActualGraphLocalScalarHolderBound U α c (actualGraphIteratedAxisDerivative I (u e)))
 {A:E→Ex₀}(h:NativeTreeMN P A)(ord:∀e,(A e).order≤m):
 ∃c≥0,∀e,ActualGraphLocalScalarHolderBound U α c ((A e).eval (u e)):=by
  induction h with
  | coeff F hp=>exact coeff F hp
  | word I=>exact words I (ord (Classical.choice (inferInstance:Nonempty E)))
  | add a b ha hb=>
    obtain ⟨L,Lp,lo⟩:=ha (fun e=>(le_max_left _ _).trans (ord e))
    obtain ⟨R,Rp,ro⟩:=hb (fun e=>(le_max_right _ _).trans (ord e))
    exact ⟨L+R,add_nonneg Lp Rp,fun e=>actualGraph_Holder_local_add U α L R _ _ (lo e) (ro e)⟩
  | mul a b ha hb=>
    obtain ⟨L,Lp,lo⟩:=ha (fun e=>(le_max_left _ _).trans (ord e))
    obtain ⟨R,Rp,ro⟩:=hb (fun e=>(le_max_right _ _).trans (ord e))
    exact ⟨2*L*R,by positivity,fun e=>actualGraph_local_scalar_Holder_product U α L R Lp Rp _ _ (lo e) (ro e)⟩

/-- Uniform Hölder price of exactly the commuted original nonstationary source.
The derivatives up to order |I|+1 are already known at the induction step,
and no higher derivative of the height is charged here. The mean-value
estimate follows the true jets along straight segments in the spatial ball. -/
theorem c30rTod6_the_full_commuted_true_quasilinear_graph_source_has_one_holder_price_for_all_regular_rooms_using_only_original_coefficients_and_strictly_lower_height_words
 {E:Type*}[Nonempty E](U:Set V)(cv:Convex ℝ U)(α:ℝ)(ap:0<α)(a1:α≤1)
 (diam:∀x∈U,∀y∈U,‖x-y‖≤1)(u:E→V→ℝ)
 (O:E→Set J)(op:∀e,IsOpen (O e))(F:E→Ix3→J→ℝ)(G:E→J→ℝ)
 (fS:∀e i,ContDiffOn ℝ ∞ (F e i) (O e))(gS:∀e,ContDiffOn ℝ ∞ (G e) (O e))
 (I:List Ix3)(ne:I≠[]):
 let j:=fun e=>actualGraphFullJetDisplay (u e)
 (∀e,MapsTo (j e) U (O e))→(∀e x,x∈U→DifferentiableAt ℝ (j e) x)→
 (∃b≥0,∀e x,x∈U→‖fderiv ℝ (j e) x‖≤b)→
 (∀n:ℕ,∃b≥0,∀e x,x∈U→(∀i,‖iteratedFDeriv ℝ n (F e i) (j e x)‖≤b) ∧ ‖iteratedFDeriv ℝ n (G e) (j e x)‖≤b)→
 (∀K:List Ix3,K.length≤I.length+1→∃c≥0,∀e,ActualGraphLocalScalarHolderBound U α c (actualGraphIteratedAxisDerivative K (u e)))→
 ∃c≥0,∀e,ActualGraphLocalScalarHolderBound U α c ((commutedAffineSource (F e) (G e) I).eval (u e)):=by
  intro j maps jd jb jets words
  obtain ⟨L,Lp,JL⟩:=jb
  let P:=FamilyPriceMN U j O
  have part(H:E→J→ℝ)(h:P H)(v:J):P (fun e=>jetPart (H e) v):=by
    refine ⟨fun e=>partial_smooth (H e) v (O e) (op e) (h.smooth e),?_⟩
    intro n
    obtain ⟨b,bp,q⟩:=h.bound (n+1)
    refine ⟨‖v‖*b,mul_nonneg (norm_nonneg _) bp,?_⟩
    intro e x hx
    have df:=((h.smooth e).fderiv_of_isOpen (op e) (m:=∞) (by simp)).contDiffAt ((op e).mem_nhds (maps e hx))
    have h₁:=norm_iteratedFDeriv_clm_apply_const (c:=v) df (by simp : (n:ℕ∞ω)≤∞)
    rw [norm_iteratedFDeriv_fderiv] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (q e x hx) (norm_nonneg _))
  have const(b:ℝ):P (fun _ _=>b):=by
    refine ⟨fun e=>contDiffOn_const,?_⟩
    intro n
    refine ⟨|b|,abs_nonneg _,?_⟩
    intro e x hx
    by_cases hn:n=0
    · subst n
      change ‖iteratedFDeriv ℝ 0 (fun _ : J => b) (j e x)‖ ≤ |b|
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    · rw [iteratedFDeriv_const_of_ne hn,Pi.zero_apply,norm_zero];exact abs_nonneg _
  have coeff(H:E→J→ℝ)(h:P H):∃c≥0,∀e,ActualGraphLocalScalarHolderBound U α c (H e∘j e):=by
    obtain ⟨C,Cp,lo⟩:=h.bound 0
    obtain ⟨D,Dp,hi⟩:=h.bound 1
    refine ⟨C+D*L,by positivity,?_⟩
    intro e
    have q(x:V)(hx:x∈U):DifferentiableAt ℝ (H e) (j e x):=((h.smooth e).contDiffAt ((op e).mem_nhds (maps e hx))).differentiableAt (by simp)
    have diff(x:V)(hx:x∈U):DifferentiableAt ℝ (H e∘j e) x:=(q x hx).comp x (jd e x hx)
    have bd(x:V)(hx:x∈U):‖fderiv ℝ (H e∘j e) x‖≤D*L:=by
      rw [fderiv_comp x (q x hx) (jd e x hx)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (by simpa only [norm_iteratedFDeriv_one] using hi e x hx) (JL e x hx) (norm_nonneg _) Dp)
    constructor
    · intro x hx;exact (by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using lo e x hx : |H e (j e x)|≤C).trans (le_add_of_nonneg_right (mul_nonneg Dp Lp))
    · intro x hx y hy
      have est:=Convex.norm_image_sub_le_of_norm_fderiv_le diff bd cv hy hx
      rw [Real.norm_eq_abs] at est
      exact est.trans ((mul_le_mul (le_add_of_nonneg_left Cp) (actualGraph_norm_le_fractional_power_on_small_scale _ α (norm_nonneg _) (diam x hx y hy) ap a1) (norm_nonneg _) (by positivity)))
  have fp(i:Ix3):P (fun e=>F e i):=by
    refine ⟨fun e=>fS e i,?_⟩
    intro n;obtain ⟨b,bp,rows⟩:=jets n;exact ⟨b,bp,fun e x hx=>(rows e x hx).1 i⟩
  have gp:P G:=by
    refine ⟨gS,?_⟩
    intro n;obtain ⟨b,bp,rows⟩:=jets n;exact ⟨b,bp,fun e x hx=>(rows e x hx).2⟩
  exact evaluateNativeTreeMN u U α (I.length+1) coeff words (nativeCommutedSourceMN part const F G fp gp I)
    (fun e=>commutedAffineSource_order (F e) (G e) I ne)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_full_commuted_true_quasilinear_graph_source_has_one_holder_price_for_all_regular_rooms_using_only_original_coefficients_and_strictly_lower_height_words
