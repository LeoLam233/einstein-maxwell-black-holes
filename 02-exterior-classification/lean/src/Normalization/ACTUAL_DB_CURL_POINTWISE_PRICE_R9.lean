import TOD2_NORM_ACTUAL_DB_FRAME_DETERMINANT_R3

/-! Quantitative path between the two exact geometric
identities for db. Both identities concern the same physical
derivative of the same shift, so the only extra terms are
the two actual vertical derivatives of the tilt. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4750
set_option maxHeartbeats 3750000

theorem norm_actual_db_to_planar_curl_pointwise_price
    (A df ℓ Ω v q Aw:Fin 2→ℝ) (C:TransverseMatrix) (O Y:Fin 3→ℝ)
    (f D G R K W N B detM curl db:ℝ)
    (r0:0<R) (k1:1≤K) (_w0:0≤W)
    (hb:1/2≤B) (hn:1/4≤N) (hm:1/2≤detM)
    (hq:∀i,|q i|≤1) (ha:∀i,|A i|≤K) (hY:∀j,|Y j|≤2)
    (hC:∀i j,|C i j|≤K) (hℓ:∀i,|ℓ i|≤K/R) (hw:∀i,|Aw i|≤W)
    (t₀:D=O 2) (t₁:∀i,A i=v i+q i) (t₂:∀i,Ω i=O i.castSucc+v i*D)
    (tw:Ω=D • A+C *ᵥ (df-G • A)+f • ℓ)
    (yread:O ⬝ᵥ Y=N*detM*db) (cread:db=B*(curl-A 0*Aw 1+A 1*Aw 0)) :
    |curl|≤96*|D|+64*K*(|df 0|+|df 1|+2*K*|G|+|f|/R)+
      W*(|A 0|+|A 1|) := by
  let J := K*(|df 0|+|df 1|+2*K*|G|+|f|/R)
  have K₀ : 0≤K := (by norm_num : (0:ℝ)≤1).trans k1
  have J₀ : 0≤J := by unfold J;positivity
  have E (i:Fin 2) : O i.castSucc=
      q i*D+(C *ᵥ (df-G • A)) i+f*ℓ i := by
    have e := congrFun tw i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
    rw [t₁,t₂] at e
    linarith only [e]
  have part (i:Fin 2) : |O i.castSucc|≤|D|+J := by
    rw [E]
    apply (abs_add_le _ _).trans
    refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
    rw [abs_mul,abs_mul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_one]
    have a (j:Fin 2) : |(df-G • A) j|≤|df j|+K*|G| := by
      change |df j-G*A j|≤_
      exact (abs_sub _ _).trans (by
        rw [abs_mul,mul_comm (|G|)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ha j) (abs_nonneg G)))
    have c (j:Fin 2) : |C i j*(df-G • A) j|≤K*(|df j|+K*|G|) := by
      rw [abs_mul]
      exact mul_le_mul (hC i j) (a j) (abs_nonneg _) K₀
    have b := (abs_add_le _ _).trans (add_le_add (c 0) (c 1))
    have u : |q i| *|D|≤|D| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hq i) (abs_nonneg D)
    have l := mul_le_mul_of_nonneg_left (hℓ i) (abs_nonneg f)
    rw [show (0:Fin 1).succ=(1:Fin 2) from rfl]
    unfold J
    nlinarith only [b,u,l,show |f| * (K/R)=K*(|f|/R) by ring]
  have a (j:Fin 3) (p:ℝ) (hh:|O j|≤p) : |O j*Y j|≤p*2 := by
    rw [abs_mul]
    exact mul_le_mul hh (hY j) (abs_nonneg _) ((abs_nonneg _).trans hh)
  have a₀ : |O (0:Fin 3)*Y 0|≤(|D|+J)*2 := a 0 _ (part 0)
  have a₁ : |O (1:Fin 3)*Y 1|≤(|D|+J)*2 := a 1 _ (part 1)
  have a₂ : |O (2:Fin 3)*Y 2|≤|D| *2 := a 2 _ (by rw [t₀])
  have dot : |O ⬝ᵥ Y|≤6*|D|+4*J := by
    simp only [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have p := (abs_add_le _ _).trans
      (add_le_add a₀ ((abs_add_le _ _).trans (add_le_add a₁ a₂)))
    change |O 0*Y 0+(O 1*Y 1+O 2*Y 2)|≤6*|D|+4*J
    linarith only [p]
  have P₀ : 0≤N*detM*B := mul_nonneg (mul_nonneg (by linarith only [hn]) (by linarith only [hm])) (by linarith only [hb])
  have P : (1/16:ℝ)≤N*detM*B := by
    have a := mul_le_mul hn hm (by norm_num : (0:ℝ)≤1/2) (by linarith only [hn])
    have b := mul_le_mul a hb (by norm_num : (0:ℝ)≤1/2)
      (mul_nonneg (by linarith only [hn]) (by linarith only [hm]))
    norm_num at b
    exact b
  rw [yread,cread,←mul_assoc,abs_mul,abs_of_nonneg P₀] at dot
  have lim := (mul_le_mul_of_nonneg_right P (abs_nonneg (curl-A 0*Aw 1+A 1*Aw 0))).trans dot
  have h₁ := mul_le_mul_of_nonneg_left (hw 1) (abs_nonneg (A 0))
  have h₂ := mul_le_mul_of_nonneg_left (hw 0) (abs_nonneg (A 1))
  have split : |curl|≤|curl-A 0*Aw 1+A 1*Aw 0|+|A 0| *|Aw 1|+|A 1| *|Aw 0| := by
    calc
      _=|(curl-A 0*Aw 1+A 1*Aw 0)+(A 0*Aw 1)-A 1*Aw 0| := by congr 1; ring
      _≤|curl-A 0*Aw 1+A 1*Aw 0+A 0*Aw 1|+|A 1*Aw 0| := abs_sub _ _
      _≤|curl-A 0*Aw 1+A 1*Aw 0|+|A 0*Aw 1|+|A 1*Aw 0| := add_le_add (abs_add_le _ _) le_rfl
      _=_ := by rw [abs_mul,abs_mul]
  rw [show 64*K*(|df 0|+|df 1|+2*K*|G|+|f|/R)=64*J by unfold J;ring]
  nlinarith only [lim,split,h₁,h₂,_w0,J₀]

end
end EMClassification
#print axioms EMClassification.norm_actual_db_to_planar_curl_pointwise_price
