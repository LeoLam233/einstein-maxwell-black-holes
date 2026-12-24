import TOD2_ANY_END_KID_20_R3
import TOD2_NORM_ORIGINAL_KID_COMMON_ACTUAL_LIMIT_R13
import TOD2_NORM_KID_ZERO_SKEW_RELATIVE_PHYSICAL_RATES

/-! The original asymptotic Killing alternative on an arbitrary initial
end: a common Llim; if Llim=0, a nonzero common translation with O₁ price
or an actual simultaneous zero of both physical Killing data on the
same marked cut. No timelikeness is used to choose the limit or its size. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.original_arbitrary_end_actual_skew_and_translation_or_zero
    (Q:OriginalKIDEndContext (M:=M) (S:=S)) :
    let T:=Q.normOriginalKIDValueVec
    let L:=Q.normOriginalKIDSkewVec
    let α:=Q.selectedEnd.exponent
    ∃ R>Q.R,∃ C>0,∃ Llim:Ix4×Ix4→ℝ,
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 Llim))∧
      (∀x:E,R≤‖x‖→‖T x‖/‖x‖+‖L x‖≤C∧‖L x-Llim‖≤C*‖x‖^(-α:ℝ))∧
      (Llim=0→
        (∃ x:E,R<‖x‖∧T x=0∧L x=0) ∨
        (∃ R'>R,∃ C'>0,∃ Tlim:Ix4→ℝ,Tlim≠0 ∧
          (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>T (r • u)) atTop (𝓝 Tlim))∧
          ∀x:E,R'≤‖x‖→‖T x-Tlim‖≤C'*‖x‖^(-α:ℝ)∧
            ‖L x‖+‖fderiv ℝ T x‖≤C'*‖x‖^(-1-α:ℝ))) := by
  intro T L α
  let e := endUnitAxis (0:Ix3)
  let b := endUnitAxis (1:Ix3)
  have ha : 0<α := Q.selectedEnd.af.1
  have eu : ‖e‖=1 := norm_original_end_axis_unit 0
  have bu : ‖b‖=1 := norm_original_end_axis_unit 1
  have es : e≠0 := fun h=>by rw [h,norm_zero] at eu; linarith only [eu]
  have bs : b≠0 := fun h=>by rw [h,norm_zero] at bu; linarith only [bu]
  have eb : inner ℝ e b=0 := norm_original_end_axes_zero_one_orthogonal
  obtain ⟨A,hA,D,d0,F⟩ := Q.norm_original_KID_vector_producer
  have QA : Q.R≤A := (le_max_left _ _).trans hA
  have transport (x:E) (hx:A<‖x‖) :
      (ContDiffAt ℝ 1 T x∧ContDiffAt ℝ 1 L x)∧
      ‖fderiv ℝ T x‖≤D*‖L x‖+D*‖x‖^(-1-α:ℝ)*‖T x‖∧
      ‖fderiv ℝ L x‖≤D*‖x‖^(-2-α:ℝ)*‖T x‖+D*‖x‖^(-1-α:ℝ)*‖L x‖ :=
    ⟨(F x hx).1,(F x hx).2.1,(F x hx).2.2.1⟩
  obtain ⟨R,rA,r0,B,B0,J,JL,LP,TG⟩ :=
    norm_KID_actual_common_skew_limit T L A α D ha d0.le e e b eu es bs eb transport
  have ca : 0≤D*B/α := by positivity
  let r:=2*R
  let C:=1+B+D*B/α
  have C0 : 0<C := by linarith only [B0,ca]
  refine ⟨r,(QA.trans_lt rA).trans_le (by dsimp [r];linarith only [r0]),C,C0,J,JL,?_,?_⟩
  · intro x hx
    have X : R≤‖x‖ := (show R≤r by dsimp [r];linarith only [r0]).trans hx
    exact ⟨(TG x X).trans (by dsimp [C];linarith only [ca]),
      (LP x hx).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C];linarith only [B0]) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · intro z
    have zero (u:E) (hu:‖u‖=1) : Tendsto (fun t:ℝ=>L (t • u)) atTop (𝓝 0) :=
      z ▸ JL u hu
    obtain ⟨R₂,r₂,p₂,Rel⟩ :=
      norm_KID_zero_common_skew_improves_actual_relative_rates T L A α D ha d0.le transport zero
    let s:=max r R₂
    have ar : A<s := r₂.trans_le (le_max_right _ _)
    by_cases NX : ∀x:E,s<‖x‖→T x≠0
    · right
      let D₂:=2*D^2/α+D
      have D₂0 : 0≤D₂ := by positivity
      obtain ⟨R₃,r₃,p₃,U,U0,p,p0,lim,err,cap⟩ :=
        norm_KID_actual_relative_common_nonzero_limit T s α D₂ ha D₂0 e e b eu es bs eb
          (fun x hx=>⟨(F x (ar.trans hx)).1.1,(Rel x ((le_max_right _ _).trans hx.le)).2⟩) NX
      let P₁:=D₂*U/α
      let P₂:=((2*D/α)+D₂)*U
      have P10 : 0≤P₁ := by positivity
      have P20 : 0≤P₂ := by positivity
      refine ⟨2*R₃,((le_max_left _ _).trans_lt r₃).trans_le (by linarith only [p₃]),
        1+P₁+P₂,by linarith only [P10,P20],p,p0,lim,?_⟩
      intro x hx
      have hR₃ : R₃≤‖x‖ := (show R₃≤2*R₃ by linarith only [p₃]).trans hx
      have hR₂ : R₂≤‖x‖ := ((le_max_right r R₂).trans r₃.le).trans hR₃
      have h := Rel x hR₂
      let w:=‖x‖^(-1-α:ℝ)
      have w0 : 0≤w := Real.rpow_nonneg (norm_nonneg _) _
      refine ⟨(err x hx).trans (mul_le_mul_of_nonneg_right (by linarith only [P20])
        (Real.rpow_nonneg (norm_nonneg _) _)),?_⟩
      calc
        _≤(2*D/α)*w*‖T x‖+D₂*w*‖T x‖ := add_le_add h.1 h.2
        _=((2*D/α)+D₂)*‖T x‖*w := by ring
        _≤P₂*w := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cap x hR₃) (by positivity)) w0
        _≤(1+P₁+P₂)*w := mul_le_mul_of_nonneg_right (by linarith only [P10]) w0
    · left
      push Not at NX
      obtain ⟨x,hx,X⟩:=NX
      have R₂x : R₂≤‖x‖ := (le_max_right r R₂).trans hx.le
      have Z := (Rel x R₂x).1
      rw [X,norm_zero,mul_zero] at Z
      exact ⟨x,(le_max_left r R₂).trans_lt hx,X,norm_le_zero_iff.mp Z⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.original_arbitrary_end_actual_skew_and_translation_or_zero
