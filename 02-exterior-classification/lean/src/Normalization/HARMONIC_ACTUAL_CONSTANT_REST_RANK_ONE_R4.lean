import TOD2_NORM_ACTUAL_HARMONIC_REST_MATRIX_LIMITS_R4
import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4

/-! Constant rest-frame normalization including an arbitrary
nonzero shift at infinity. The spatial square root is literal
rank one, never divided by the length of the shift. This also
covers zero shift with the same map. -/
namespace EMClassification
open scoped Topology
noncomputable section
set_option autoImplicit false

def normOriginalRestRank (m x:SpaceModel) : SpaceModel:=inner ℝ m x • m

def normOriginalRestRankLength (m:SpaceModel) : ℝ:=Real.sqrt (1+ inner ℝ m m)

def normOriginalRestRankForward (m x:SpaceModel) : SpaceModel:=
  x+(normOriginalRestRankLength m+1)⁻¹ • normOriginalRestRank m x

def normOriginalRestRankBackward (m x:SpaceModel) : SpaceModel:=
  x-(normOriginalRestRankLength m*(normOriginalRestRankLength m+1))⁻¹ • normOriginalRestRank m x

theorem norm_original_rest_rank_length_pos_square (m:SpaceModel) :
    0<normOriginalRestRankLength m ∧ (normOriginalRestRankLength m)^2=1+ inner ℝ m m := by
  have n : 0≤ inner ℝ m m := real_inner_self_nonneg
  unfold normOriginalRestRankLength
  exact ⟨Real.sqrt_pos.2 (by linarith only [n]),Real.sq_sqrt (by linarith only [n])⟩

theorem norm_original_rest_rank_constants_exact (m:SpaceModel) :
    let s:=normOriginalRestRankLength m
    let a:=(s+1)⁻¹
    let b:=(s*(s+1))⁻¹
    2*a+a^2* inner ℝ m m=1 ∧ a-b-a*b* inner ℝ m m=0 := by
  intro s a b
  obtain ⟨s0,H⟩ := norm_original_rest_rank_length_pos_square m
  change 0<s at s0
  change s^2=1+ inner ℝ m m at H
  have Q : inner ℝ m m=s^2-1 := by linarith only [H]
  have p : s+1≠0 := (by positivity : 0<s+1).ne'
  change 2*(s+1)⁻¹+((s+1)⁻¹)^2* inner ℝ m m=1 ∧
    (s+1)⁻¹-(s*(s+1))⁻¹-(s+1)⁻¹*(s*(s+1))⁻¹* inner ℝ m m=0
  rw [Q]
  constructor <;> field_simp [s0.ne',p] <;> ring

theorem norm_original_rest_rank_true_cartesian_metric (m x y:SpaceModel) :
    inner ℝ (normOriginalRestRankForward m x) (normOriginalRestRankForward m y)=
      inner ℝ x y+(inner ℝ m x)*(inner ℝ m y) := by
  let a:=(normOriginalRestRankLength m+1)⁻¹
  have C : 2*a+a^2* inner ℝ m m=1 := (norm_original_rest_rank_constants_exact m).1
  change inner ℝ (x+a • (inner ℝ m x • m)) (y+a • (inner ℝ m y • m))=_
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x m]
  nlinarith only [congrArg (fun z:ℝ=>z*(inner ℝ x m)*(inner ℝ m y)) C]

theorem norm_original_rest_rank_true_both_inverses (m x:SpaceModel) :
    normOriginalRestRankBackward m (normOriginalRestRankForward m x)=x ∧
      normOriginalRestRankForward m (normOriginalRestRankBackward m x)=x := by
  let a:=(normOriginalRestRankLength m+1)⁻¹
  let b:=(normOriginalRestRankLength m*(normOriginalRestRankLength m+1))⁻¹
  let n:=inner ℝ m m
  let c:=inner ℝ m x
  have C : a-b-a*b*n=0 := (norm_original_rest_rank_constants_exact m).2
  constructor
  · change x+a • (c • m)-b • (inner ℝ m (x+a • (c • m)) • m)=x
    simp only [inner_add_right,real_inner_smul_right,smul_smul]
    rw [add_sub_assoc,←sub_smul]
    change x+(a*c-b*(c+(a*c)*n)) • m=x
    rw [show a*c-b*(c+(a*c)*n)=(a-b-a*b*n)*c by ring,C,zero_mul,zero_smul,add_zero]
  · change x-b • (c • m)+a • (inner ℝ m (x-b • (c • m)) • m)=x
    simp only [inner_sub_right,real_inner_smul_right,smul_smul]
    rw [sub_eq_add_neg,add_assoc,←neg_smul,←add_smul]
    change x+(-(b*c)+a*(c-(b*c)*n)) • m=x
    rw [show -(b*c)+a*(c-(b*c)*n)=(a-b-a*b*n)*c by ring,C,zero_mul,zero_smul,add_zero]

def normOriginalRestTrueConstantMap (a:ℝ) (m:SpaceModel) (x:ℝ×SpaceModel) : ℝ×SpaceModel:=
  (a*x.1- inner ℝ m x.2,normOriginalRestRankForward m x.2)

def normOriginalRestTrueConstantInverse (a:ℝ) (m:SpaceModel) (y:ℝ×SpaceModel) : ℝ×SpaceModel:=
  let x:=normOriginalRestRankBackward m y.2
  ((y.1+ inner ℝ m x)/a,x)

theorem norm_original_actual_rest_constant_left_right
    (a:ℝ) (a0:0<a) (m:SpaceModel) (x:ℝ×SpaceModel) :
    normOriginalRestTrueConstantInverse a m (normOriginalRestTrueConstantMap a m x)=x ∧
      normOriginalRestTrueConstantMap a m (normOriginalRestTrueConstantInverse a m x)=x := by
  unfold normOriginalRestTrueConstantInverse normOriginalRestTrueConstantMap
  dsimp only
  rw [(norm_original_rest_rank_true_both_inverses m x.2).1,
      (norm_original_rest_rank_true_both_inverses m x.2).2]
  constructor <;> apply Prod.ext
  · field_simp [a0.ne']
    ring
  · rfl
  · field_simp [a0.ne']
    ring
  · rfl

theorem norm_original_actual_rest_constant_map_reads_same_limit
    (a:ℝ) (m:SpaceModel) (x y:ℝ×SpaceModel) :
    -(normOriginalRestTrueConstantMap a m x).1*(normOriginalRestTrueConstantMap a m y).1+
      inner ℝ (normOriginalRestTrueConstantMap a m x).2 (normOriginalRestTrueConstantMap a m y).2=
      -(a^2)*x.1*y.1+a*x.1*(inner ℝ m y.2)+a*y.1*(inner ℝ m x.2)+(inner ℝ x.2 y.2) := by
  change -(a*x.1- inner ℝ m x.2)*(a*y.1- inner ℝ m y.2)+
    inner ℝ (normOriginalRestRankForward m x.2) (normOriginalRestRankForward m y.2)=_
  rw [norm_original_rest_rank_true_cartesian_metric]
  ring

end
end EMClassification
#print axioms EMClassification.norm_original_rest_rank_true_cartesian_metric
#print axioms EMClassification.norm_original_rest_rank_true_both_inverses
#print axioms EMClassification.norm_original_actual_rest_constant_left_right
#print axioms EMClassification.norm_original_actual_rest_constant_map_reads_same_limit
