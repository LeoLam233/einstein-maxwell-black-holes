import C30RTod5TheSameOriginalPhysicalConformalFrameReadsTheTrueFourMaxwellDifferentialsAndTheirSharpOpticalDefectR2
import C30RTod5TheSameSmoothRegisteredMaxwellFieldsKeepTheirSignedWeightedDefectFromTheTwoRealOpticalHands
import C30RTod5TheSameActualOpticalGraphFixesItsNormalizedShiftAndLapseInBothPossiblePhysicalHandsR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel

def C30RTod5OriginalPhysicalMaxwellGraphPoint
    (h:SpatialCov2)(L:E→ℝ)(W:E→V3)(Er Φ:E→ℂ)(En Zn:E→V3)(x:E):Prop:=
  ∃ (γ:SpinRealMatrix) (A R:ℝ)(S:ActualPairSlot)(e X:V3),
    ActualGraphOnMeasuredOpticalMetric γ (h x) (L x) S.n X A R ∧
    (∀i j,(L x)^2*h x i j=γ i j-(L x)^2*W x i*W x j) ∧
    PaperFourRows h x S e X Er Φ ∧
    S.p=(actualWeakErnstP Er x).re ∧
    S.a=(actualWeakErnstC Er Φ x).re ∧ S.j=(actualWeakErnstC Er Φ x).im ∧
    En x=EStar S e (-(actualWeakErnstP Er x).im) ∧ Zn x=cross3 X S.c

theorem c30rTod5_the_actually_registered_point_of_the_original_Gauss_field_is_one_of_its_two_true_physical_Maxwell_models
    (h:SpatialCov2)(L:E→ℝ)(W:E→V3)(Er Φ:E→ℂ)(En Zn:E→V3)(x:E)
    (lp:0<L x)(sy:∀i j,h x i j=h x j i)(po:∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (room:C30RTod5OriginalPhysicalMaxwellGraphPoint h L W Er Φ En Zn x):
    let Z:=(actualSpinFrame (h x)).transpose *ᵥ W x
    let a:=(Real.sqrt (1+sq3 Z))⁻¹
    let Y:=a • Z
    let X:=L x • Z
    let f:=fun x=>(actualWeakErnstP Er x).re
    let b:=fun x=> -(actualWeakErnstP Er x).im
    let p:=fun x=>(actualWeakErnstC Er Φ x).re
    let j:=fun x=>(actualWeakErnstC Er Φ x).im
    let m:=f x+1-(p x^2+j x^2)/2
    let P:=a • c30rTod5TrueConformalNativeCovector h L f x
    let Q:=(-a) • c30rTod5TrueConformalNativeCovector h L b x
    let P₁:=(-a) • c30rTod5TrueConformalNativeCovector h L p x
    let Q₁:=(-a) • c30rTod5TrueConformalNativeCovector h L j x
    let g:=actualNativeFrameD h (fun y=>Real.log (L y)) x
    (1/2:ℝ)≤1-sq3 Y → (1/2:ℝ)≤1-sq3 ((-1:ℝ) • Y) →
    ∀s:ℝ,
      En x-(s/2) • Zn x-g=c30rTod5PhysicalMaxwellSignedError Y P Q P₁ Q₁ X g (p x) (j x) (b x) m s ∨
      En x-(s/2) • Zn x-g=c30rTod5PhysicalMaxwellSignedError ((-1:ℝ) • Y) P Q P₁ Q₁
        ((-1:ℝ) • X) g (p x) (j x) (b x) m s:=by
  intro Z a Y X f b p j m P Q P₁ Q₁ g sub sub' s
  obtain ⟨γ,A,R,S,e,X₀,old,gram,four,pr,ar,jr,ee,zz⟩:=room
  obtain ⟨np,α,read,choose⟩:=
    c30rTod5_the_actual_rank_shift_and_its_physical_lapse_keep_the_same_harmonic_conormal_in_either_handed_reader
      γ (h x) (L x) S.n A R X₀ (W x) lp sy po old gram
  have aL:a=L x/S.n:=read
  have same:S.n*a=L x:=by
    rw [aL,div_eq_mul_inv,←mul_assoc,mul_comm S.n (L x),mul_assoc,mul_inv_cancel₀ np.ne',mul_one]
  have shift:S.n⁻¹ • X₀=Y ∨ S.n⁻¹ • X₀=(-1:ℝ) • Y:=by
    have sh:=choose 1 (Or.inl rfl)
    change S.n⁻¹ • ((1:ℝ) • X₀)=a • Z ∨ S.n⁻¹ • ((1:ℝ) • X₀)=(-a) • Z at sh
    simpa only [Y,one_smul,smul_smul,neg_one_mul] using sh
  have pre(u:E→ℝ):S.n⁻¹ • actualNativeFrameD h u x=
      a • c30rTod5TrueConformalNativeCovector h L u x:=by
    rw [c30rTod5_the_same_physical_conformal_frame_reads_the_original_harmonic_differential_before_and_after_both_positive_lapses
      h L x lp sy po u,smul_smul,mul_comm S.n⁻¹ (L x),←div_eq_mul_inv,←aL]
  have neg(u:E→ℝ):(-S.n⁻¹) • actualNativeFrameD h u x=
      (-a) • c30rTod5TrueConformalNativeCovector h L u x:=by
    rw [neg_smul,pre,neg_smul]
  have rr:=c30rTod5_the_same_original_four_true_Maxwell_rows_normalize_by_only_their_own_positive_normal_lapse
    S.n X₀ e S.magnetic S.E₁ S.B₁ (actualNativeFrameD h f x) (actualNativeFrameD h b x)
      (actualNativeFrameD h p x) (actualNativeFrameD h j x) np four
  change S.n⁻¹ • actualNativeFrameD h f x=e-cross3 (S.n⁻¹ • X₀) S.magnetic ∧
    (-S.n⁻¹) • actualNativeFrameD h b x=S.magnetic+cross3 (S.n⁻¹ • X₀) e ∧
    (-S.n⁻¹) • actualNativeFrameD h p x=S.E₁-cross3 (S.n⁻¹ • X₀) S.B₁ ∧
    (-S.n⁻¹) • actualNativeFrameD h j x=S.B₁+cross3 (S.n⁻¹ • X₀) S.E₁ at rr
  rw [pre f,neg b,neg p,neg j] at rr
  have mE:S.m=m:=by rw [S.m_exact,pr,ar,jr]
  have C:m • S.c=S.magnetic+p x • S.B₁-j x • S.E₁:=by
    rw [←mE,S.B_exact,ar,jr]
    unfold qRaw
    change S.m • S.c=S.m • S.c-(p x • S.B₁-j x • S.E₁)+p x • S.B₁-j x • S.E₁
    abel
  have mm:0<m:=mE ▸ S.m_pos
  have pair:P=e-cross3 (S.n⁻¹ • X₀) S.magnetic ∧ Q=S.magnetic+cross3 (S.n⁻¹ • X₀) e ∧
    P₁=S.E₁-cross3 (S.n⁻¹ • X₀) S.B₁ ∧ Q₁=S.B₁+cross3 (S.n⁻¹ • X₀) S.E₁ ∧
    0<m ∧ m • S.c=S.magnetic+p x • S.B₁-j x • S.E₁:=
    ⟨rr.1,rr.2.1,rr.2.2.1,rr.2.2.2,mm,C⟩
  have native:En x-(s/2) • Zn x-g=e-(b x/2) • S.c-(s/2) • cross3 X₀ S.c-g:=by
    rw [ee,zz];rfl
  have lift:S.n • (S.n⁻¹ • X₀)=X₀:=by rw [smul_smul,mul_inv_cancel₀ np.ne',one_smul]
  rcases shift with y|y
  · left
    have xeq:X₀=X:=by
      rw [←lift,y]
      change S.n • (a • Z)=L x • Z
      rw [smul_smul,same]
    rw [y] at pair
    rw [native,xeq]
    exact c30rTod5_the_two_solved_models_register_their_own_same_true_signed_electric_error_before_any_derivative
      Y P Q P₁ Q₁ X g e S.magnetic S.E₁ S.B₁ S.c (p x) (j x) (b x) m s pair
        ((by norm_num:(0:ℝ)<1/2).trans_le sub)
  · right
    have xeq:X₀=(-1:ℝ) • X:=by
      rw [←lift,y]
      change S.n • ((-1:ℝ) • (a • Z))=(-1:ℝ) • (L x • Z)
      calc
        _=(-1:ℝ) • (S.n • (a • Z)):=smul_comm S.n (-1:ℝ) (a • Z)
        _=_:=congrArg (fun v:V3=>(-1:ℝ) • v) (by rw [smul_smul,same])
    rw [y] at pair
    rw [native,xeq]
    exact c30rTod5_the_two_solved_models_register_their_own_same_true_signed_electric_error_before_any_derivative
      ((-1:ℝ) • Y) P Q P₁ Q₁ ((-1:ℝ) • X) g e S.magnetic S.E₁ S.B₁ S.c (p x) (j x) (b x) m s pair
        ((by norm_num:(0:ℝ)<1/2).trans_le sub')

#print axioms c30rTod5_the_actually_registered_point_of_the_original_Gauss_field_is_one_of_its_two_true_physical_Maxwell_models
end
end EMClassification.Tod4
