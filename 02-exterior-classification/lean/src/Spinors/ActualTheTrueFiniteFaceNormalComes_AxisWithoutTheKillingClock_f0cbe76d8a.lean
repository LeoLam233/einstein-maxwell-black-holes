import integration_tod3.SpinActualNativeGammaSmooth

/-! At a finite original face T is tangent, so it cannot provide
the transverse stationary coordinate. A genuine future timelike
regular-chart axis is sufficient. Orthogonally project it off
the same actual three tangent columns in g_b and normalize. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

def actualNativeFiniteFaceGram (B : ChartBilinear) (V : Ix3→SpaceTimeModel) : SpinRealMatrix :=
  Matrix.of (fun i j=>B (V i) (V j))

def actualNativeFiniteFaceTangentialCoefficient
    (B : ChartBilinear) (V : Ix3→SpaceTimeModel) (K : SpaceTimeModel) : Tangent :=
  ((actualNativeFiniteFaceGram B V)⁻¹).mulVec (fun j=>B K (V j))

def actualNativeFiniteFaceOrthogonalTimelikePart
    (B : ChartBilinear) (V : Ix3→SpaceTimeModel) (K : SpaceTimeModel) : SpaceTimeModel :=
  K-∑ i : Ix3,actualNativeFiniteFaceTangentialCoefficient B V K i • V i

def actualNativeFiniteFaceFutureNormal
    (B : ChartBilinear) (V : Ix3→SpaceTimeModel) (K : SpaceTimeModel) : SpaceTimeModel :=
  let p := actualNativeFiniteFaceOrthogonalTimelikePart B V K
  (Real.sqrt (-(B p p)))⁻¹ • p

theorem actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
    (B : ChartBilinear) (V : Ix3→SpaceTimeModel) (K : SpaceTimeModel)
    (sym : ∀ v w,B v w=B w v)
    (pos : ∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) a)
    (Ktime : B K K<0) :
    let p := actualNativeFiniteFaceOrthogonalTimelikePart B V K
    let n := actualNativeFiniteFaceFutureNormal B V K
    B p p≤B K K ∧ B n n= -1 ∧ B n K<0 ∧ (∀ i,B n (V i)=0) ∧
      ∀ (T : SpaceTimeModel) (a : Tangent),T=(∑ i : Ix3,a i • V i)→ -B T n=0 := by
  intro p n
  let h := actualNativeFiniteFaceGram B V
  let a := actualNativeFiniteFaceTangentialCoefficient B V K
  let w := ∑ i : Ix3,a i • V i
  let q : Tangent := fun i=>B K (V i)
  have hs (i j : Ix3) : h i j=h j i := sym (V i) (V j)
  have H : IsUnit h.det := actual_native_spin_h_det_unit h hs pos
  have Q : h.mulVec a=q := by
    change h.mulVec (h⁻¹.mulVec q)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ H,Matrix.one_mulVec]
  have Bwv (j : Ix3) : B w (V j)=q j := by
    rw [←Q]
    simp only [w,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mulVec_apply]
    apply Finset.sum_congr rfl
    intro i _
    change a i*B (V i) (V j)=B (V j) (V i)*a i
    rw [sym (V i) (V j),mul_comm (a i)]
  have orth (i : Ix3) : B p (V i)=0 := by
    change B (K-w) (V i)=0
    rw [map_sub,_root_.sub_apply,Bwv]
    exact sub_self _
  have pw : B p w=0 := by
    simp only [w,map_sum,map_smul,orth,smul_zero,Finset.sum_const_zero]
  have wp : B w p=0 := (sym w p).trans pw
  have ww : B w w=spinPhysicalQuadratic h a := by
    unfold spinPhysicalQuadratic
    simp only [w,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change a i*(a j*B (V j) (V i))=B (V i) (V j)*a i*a j
    rw [sym (V j) (V i)]
    ring
  have wpos : 0≤B w w := by
    rw [ww]
    by_cases A₀ : a=0
    · simp [A₀,spinPhysicalQuadratic]
    · exact (pos a A₀).le
  have Kread : K=p+w := by change K=K-w+w; abel
  have P : B p p≤B K K := by
    calc
      _≤B p p+B w w := le_add_of_nonneg_right wpos
      _=B (p+w) (p+w) := by
        have L : B (p+w) p=B p p+B w p := by rw [map_add,_root_.add_apply]
        have R : B (p+w) w=B p w+B w w := by rw [map_add,_root_.add_apply]
        rw [map_add (B (p+w)) p w,L,R,pw,wp,add_zero,zero_add]
      _=B K K := by rw [←Kread]
  have neg : 0< -(B p p) := neg_pos.mpr (P.trans_lt Ktime)
  let r := Real.sqrt (-(B p p))
  have rp : 0<r := Real.sqrt_pos.2 neg
  have r2 : r^2= -(B p p) := Real.sq_sqrt neg.le
  have nn : B n n= -1 := by
    change B (r⁻¹ • p) (r⁻¹ • p)=_
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    have E : r⁻¹*(r⁻¹*B p p)=-(r⁻¹*r)^2 := by rw [←neg_eq_iff_eq_neg.mpr r2];ring
    rw [E,inv_mul_cancel₀ rp.ne']
    norm_num
  have nk : B n K<0 := by
    rw [Kread]
    change B (r⁻¹ • p) (p+w)<0
    have D : B p (p+w)=B p p := by rw [map_add,pw,add_zero]
    rw [map_smul,_root_.smul_apply,smul_eq_mul,D]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr rp) (P.trans_lt Ktime)
  have Hn (i : Ix3) : B n (V i)=0 := by
    change B (r⁻¹ • p) (V i)=0
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,orth,mul_zero]
  refine ⟨P,nn,nk,Hn,?_⟩
  intro T a r
  rw [r,sym (∑ i : Ix3,a i • V i) n]
  simp only [map_sum,map_smul,Hn,smul_zero,Finset.sum_const_zero,neg_zero]

#print axioms actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
end
end EMClassification.Tod3.SpinEnd

