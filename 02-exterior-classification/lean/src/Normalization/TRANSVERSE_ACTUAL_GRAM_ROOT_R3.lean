import TOD2_NORM_TRANSVERSE_ROTATION_R2

/-! C30R L453: the actual positive inverse square root of
a positive two-by-two Gram matrix, using its explicit
Cayley–Hamilton formula with no eigenframe chosen. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 2000000

def normTransverseGram (a b c : ℝ) : TransverseMatrix := !![a,b;b,c]
def normTransverseGramDiscriminant (a b c : ℝ) : ℝ := Real.sqrt (a*c-b^2)
def normTransverseGramTraceRoot (a b c : ℝ) : ℝ :=
  Real.sqrt (a+c+2*normTransverseGramDiscriminant a b c)

def normTransverseGramRoot (a b c : ℝ) : TransverseMatrix :=
  let s := normTransverseGramDiscriminant a b c
  let t := normTransverseGramTraceRoot a b c
  t⁻¹ • (!![a+s,b;b,c+s]:TransverseMatrix)

def normTransverseGramInverseRoot (a b c : ℝ) : TransverseMatrix :=
  let s := normTransverseGramDiscriminant a b c
  let t := normTransverseGramTraceRoot a b c
  (s*t)⁻¹ • (!![c+s,-b;-b,a+s]:TransverseMatrix)

theorem norm_transverse_gram_root_actual_inverse
    (a b c : ℝ) (pa : 0<a) (pc : 0<c) (pd : 0<a*c-b^2) :
    let G := normTransverseGram a b c
    let B := normTransverseGramRoot a b c
    let M := normTransverseGramInverseRoot a b c
    B*B=G ∧ M*B=1 ∧ B*M=1 ∧ Mᵀ=M ∧ M*G*Mᵀ=1 ∧ IsUnit M.det := by
  intro G B M
  let s := normTransverseGramDiscriminant a b c
  let t := normTransverseGramTraceRoot a b c
  let P : TransverseMatrix := !![a+s,b;b,c+s]
  let Q : TransverseMatrix := !![c+s,-b;-b,a+s]
  have hs : 0<s := Real.sqrt_pos.2 pd
  have hsSq : s^2=a*c-b^2 := Real.sq_sqrt pd.le
  have T : 0<a+c+2*s := by linarith only [pa,pc,hs]
  have ht : 0<t := Real.sqrt_pos.2 T
  have htSq : t^2=a+c+2*s := Real.sq_sqrt T.le
  have ta := congrArg (fun y:ℝ=>a*y) htSq
  have tb := congrArg (fun y:ℝ=>b*y) htSq
  have tc := congrArg (fun y:ℝ=>c*y) htSq
  have ts := congrArg (fun y:ℝ=>s*y) htSq
  have PP : P*P=t^2 • G := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,G,normTransverseGram,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;>
      nlinarith only [hsSq,htSq,ta,tb,tc]
  have QP : Q*P=(s*t^2) • (1:TransverseMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;>
      nlinarith only [hsSq,htSq,ts]
  have PQ : P*Q=(s*t^2) • (1:TransverseMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;>
      nlinarith only [hsSq,htSq,ts]
  have bb : B*B=G := by
    change (t⁻¹ • P)*(t⁻¹ • P)=G
    rw [Matrix.smul_mul,Matrix.mul_smul,PP,smul_smul,smul_smul]
    rw [show t⁻¹*t⁻¹*t^2=1 by field_simp [ht.ne'],one_smul]
  have mb : M*B=1 := by
    change ((s*t)⁻¹ • Q)*(t⁻¹ • P)=1
    rw [Matrix.smul_mul,Matrix.mul_smul,QP,smul_smul,smul_smul]
    rw [show (s*t)⁻¹*t⁻¹*(s*t^2)=1 by field_simp [hs.ne',ht.ne'],one_smul]
  have bm : B*M=1 := by
    change (t⁻¹ • P)*((s*t)⁻¹ • Q)=1
    rw [Matrix.smul_mul,Matrix.mul_smul,PQ,smul_smul,smul_smul]
    rw [show t⁻¹*(s*t)⁻¹*(s*t^2)=1 by field_simp [hs.ne',ht.ne'],one_smul]
  have sy : Mᵀ=M := by
    change (((s*t)⁻¹ • Q):TransverseMatrix)ᵀ=(s*t)⁻¹ • Q
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have orth : M*G*Mᵀ=1 := by
    rw [sy,←bb,←mul_assoc,mb,one_mul,bm]
  have detm : IsUnit M.det := by
    have w := congrArg Matrix.det mb
    rw [Matrix.det_mul,Matrix.det_one] at w
    rw [isUnit_iff_ne_zero]
    intro n
    rw [n,zero_mul] at w
    exact zero_ne_one w
  exact ⟨bb,mb,bm,sy,orth,detm⟩

theorem norm_transverse_gram_inverse_root_at_identity :
    normTransverseGramInverseRoot 1 0 1=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normTransverseGramInverseRoot,normTransverseGramTraceRoot,
      normTransverseGramDiscriminant,Matrix.one_apply,smul_eq_mul] <;>
    rw [show Real.sqrt (4:ℝ)=2 from (congrArg Real.sqrt (show (4:ℝ)=(2:ℝ)^2 by norm_num)).trans (Real.sqrt_sq (by norm_num))] <;> norm_num

end
end EMClassification
#print axioms EMClassification.norm_transverse_gram_root_actual_inverse
#print axioms EMClassification.norm_transverse_gram_inverse_root_at_identity

