import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_TILTED_DIFFERENCE_QUOTIENT_CHORD_RETAINS_ONE_UNIFORM_ADMISSIBLE_PRESSURE_IN_THE_SAME_NATIVE_ROOM
import TOD4_GRAPH_PHYSICAL_ANGLE_R2

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators
noncomputable section

set_option maxHeartbeats 8400000 in
/-- Reverse Cauchy for two vectors in the same physical time cone,
in the form needed for a common negative square margin. The
unchanged space directions of the graph need not form a positive
annihilator of its Killing field. -/
theorem actualGraph_true_same_future_lorentz_square_floor_also_bounds_the_mixed_pair
    (u v : SpaceTimeModel) (p : ℝ) (p₀ : 0≤p)
    (u₀ : 0≤u 0) (v₀ : 0≤v 0)
    (hu : p≤ -graphMinkowskiPair u u) (hv : p≤ -graphMinkowskiPair v v) :
    p≤ -graphMinkowskiPair u v := by
  let a := u 0
  let b := v 0
  let A := ∑ i : Ix3,(u i.succ)^2
  let B := ∑ i : Ix3,(v i.succ)^2
  let Q := Real.sqrt A*Real.sqrt B
  let C := ∑ i : Ix3,u i.succ*v i.succ
  have A₀ : 0≤A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have B₀ : 0≤B := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have Q₀ : 0≤Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have J : Q^2=A*B := by
    rw [show Q^2=(Real.sqrt A)^2*(Real.sqrt B)^2 by dsimp only [Q]; ring,
      Real.sq_sqrt A₀,Real.sq_sqrt B₀]
  have su : A+p≤a^2 := by
    change p≤ -(-(u 0*u 0)+∑ i : Ix3,u i.succ*u i.succ) at hu
    have R : p≤ -(-(a*a)+A) := by simpa only [a,A,pow_two] using hu
    nlinarith only [R]
  have sv : B+p≤b^2 := by
    change p≤ -(-(v 0*v 0)+∑ i : Ix3,v i.succ*v i.succ) at hv
    have R : p≤ -(-(b*b)+B) := by simpa only [b,B,pow_two] using hv
    nlinarith only [R]
  have cross : C≤Q := by
    have q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Ix3=>u i.succ) (fun i : Ix3=>v i.succ)
    change C^2≤A*B at q
    rw [←J,←sq_abs C] at q
    exact (le_abs_self C).trans ((sq_le_sq₀ (abs_nonneg _) Q₀).mp q)
  have agree : 0≤A+B-2*Q := by
    have U := Real.sq_sqrt A₀
    have V := Real.sq_sqrt B₀
    have E : (Real.sqrt A-Real.sqrt B)^2=A+B-2*Q := by
      calc
        _=(Real.sqrt A)^2+(Real.sqrt B)^2-2*Q := by dsimp only [Q]; ring
        _=_ := by rw [U,V]
    exact E ▸ sq_nonneg _
  have bottom : (p+Q)^2≤(A+p)*(B+p) := by
    have E : (A+p)*(B+p)-(p+Q)^2=p*(A+B-2*Q) := by
      linear_combination -J
    exact sub_nonneg.mp (E.symm ▸ mul_nonneg p₀ agree)
  have top : (A+p)*(B+p)≤(a*b)^2 := by
    rw [mul_pow]
    exact mul_le_mul su sv (add_nonneg B₀ p₀) (sq_nonneg _)
  have D : p+Q≤a*b :=
    (sq_le_sq₀ (add_nonneg p₀ Q₀) (mul_nonneg u₀ v₀)).mp (bottom.trans top)
  change p≤ -(-(a*b)+C)
  linarith only [D,cross]

set_option maxHeartbeats 9800000 in
/-- In a single true Lorentz frame (not necessarily one with a
timelike stationary column), a convex chord of two conormals in the
same oriented cone keeps the entire positive pressure margin. The
physical normalized evaluation on the actual stationary direction
remains one, independently of that direction's causal character. -/
theorem actualGraph_true_stationary_conormal_chord_keeps_its_full_margin_without_requiring_a_timelike_killing_direction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E→L[ℝ]E→L[ℝ]ℝ) (J : E≃L[ℝ]SpaceTimeModel)
    (sym : ∀ a b,B a b=B b a)
    (read : ∀ a b,B a b=graphMinkowskiPair (J a) (J b))
    (w : E→L[ℝ]ℝ) (a b : E)
    (wa : w a=1) (wb : w b=1)
    (sign : (0≤J a 0∧0≤J b 0)∨(J a 0≤0∧J b 0≤0))
    (p t : ℝ) (p₀ : 0≤p) (t₀ : 0≤t) (t₁ : t≤1)
    (P : p≤ -B a a) (Q : p≤ -B b b) :
    let c := (1-t)•a+t•b
    w c=1∧p≤ -B c c := by
  intro c
  have drive : p≤ -B a b := by
    rw [read a a] at P
    rw [read b b] at Q
    rw [read a b]
    rcases sign with S|S
    · exact actualGraph_true_same_future_lorentz_square_floor_also_bounds_the_mixed_pair
        (J a) (J b) p p₀ S.1 S.2 P Q
    · have s1 : 0≤(-J a) 0 := neg_nonneg.mpr S.1
      have s2 : 0≤(-J b) 0 := neg_nonneg.mpr S.2
      have same (u v : SpaceTimeModel) :
          graphMinkowskiPair (-u) (-v)=graphMinkowskiPair u v := by
        simp only [graphMinkowskiPair,PiLp.neg_apply,neg_mul_neg]
      have C := actualGraph_true_same_future_lorentz_square_floor_also_bounds_the_mixed_pair
        (-J a) (-J b) p p₀ s1 s2 (by rwa [same]) (by rwa [same])
      rwa [same] at C
  have W : 0≤1-t := sub_nonneg.mpr t₁
  refine ⟨?_,?_⟩
  · dsimp only [c]
    simp only [map_add,map_smul,wa,wb,smul_eq_mul]
    ring
  · have expr :
        -B c c=(1-t)^2*(-B a a)+2*(1-t)*t*(-B a b)+t^2*(-B b b) := by
      dsimp only [c]
      simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      rw [sym b a]
      ring
    rw [expr]
    calc
      p=(1-t)^2*p+2*(1-t)*t*p+t^2*p := by ring
      _≤_ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left P (sq_nonneg _))
        (mul_le_mul_of_nonneg_left drive (mul_nonneg (mul_nonneg (by norm_num) W) t₀)))
        (mul_le_mul_of_nonneg_left Q (sq_nonneg _))

set_option maxHeartbeats 5800000 in
/-- Use an actual common metric at the intermediate graph jet.
The compact slope bound pays the error in replacing the two endpoint
metrics by this metric. Orientation is tested in its physical frame;
this applies in the stationary charts in an ergoregion as well as
in the tilted chart. -/
theorem actualGraph_close_original_metrics_pay_a_common_stationary_pressure_chord_on_the_same_future_side
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B B₀ B₁ : E→L[ℝ]E→L[ℝ]ℝ) (J : E≃L[ℝ]SpaceTimeModel)
    (sym : ∀ a b,B a b=B b a)
    (read : ∀ a b,B a b=graphMinkowskiPair (J a) (J b))
    (w : E→L[ℝ]ℝ) (a b : E) (wa : w a=1) (wb : w b=1)
    (sign : (0≤J a 0∧0≤J b 0)∨(J a 0≤0∧J b 0≤0))
    (p M δ t : ℝ) (p₀ : 0<p) (M₀ : 0≤M) (δ₀ : 0≤δ)
    (cost : δ*M^2≤p/2) (AM : ‖a‖≤M) (BM : ‖b‖≤M)
    (t₀ : 0≤t) (t₁ : t≤1)
    (d₀ : ‖B-B₀‖≤δ) (d₁ : ‖B-B₁‖≤δ)
    (P : p≤ -B₀ a a) (Q : p≤ -B₁ b b) :
    let c := (1-t)•a+t•b
    w c=1 ∧ p/2≤ -B c c ∧ 0< -B c c ∧ ‖c‖≤M := by
  intro c
  have err (C : E→L[ℝ]E→L[ℝ]ℝ) (u : E) (U : ‖u‖≤M) (d : ‖B-C‖≤δ) :
      |B u u-C u u|≤p/2 := by
    have quo : ‖(B-C) u u‖≤‖B-C‖*‖u‖*‖u‖ :=
      (((B-C) u).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((B-C).le_opNorm u) (norm_nonneg _))
    have m₁ : ‖B-C‖*‖u‖*‖u‖≤δ*M*M :=
      mul_le_mul (mul_le_mul d U (norm_nonneg _) δ₀) U (norm_nonneg _) (mul_nonneg δ₀ M₀)
    have E : ‖(B-C) u u‖=|B u u-C u u| := by rw [Real.norm_eq_abs]; rfl
    have E' : δ*M*M≤p/2 := by simpa only [pow_two,mul_assoc] using cost
    exact E ▸ (quo.trans (m₁.trans E'))
  have Pa : p/2≤ -B a a := by linarith only [P,(abs_le.mp (err B₀ a AM d₀)).2]
  have Pb : p/2≤ -B b b := by linarith only [Q,(abs_le.mp (err B₁ b BM d₁)).2]
  have T : 0≤1-t := sub_nonneg.mpr t₁
  have C := actualGraph_true_stationary_conormal_chord_keeps_its_full_margin_without_requiring_a_timelike_killing_direction
    B J sym read w a b wa wb sign (p/2) t (half_pos p₀).le t₀ t₁ Pa Pb
  refine ⟨C.1,C.2,(half_pos p₀).trans_le C.2,?_⟩
  calc
    ‖c‖≤‖(1-t)•a‖+‖t•b‖ := norm_add_le _ _
    _=(1-t)*‖a‖+t*‖b‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg T,abs_of_nonneg t₀]
    _≤(1-t)*M+t*M := add_le_add (mul_le_mul_of_nonneg_left AM T) (mul_le_mul_of_nonneg_left BM t₀)
    _=M := by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_same_future_lorentz_square_floor_also_bounds_the_mixed_pair
#print axioms EMClassification.Tod4.actualGraph_true_stationary_conormal_chord_keeps_its_full_margin_without_requiring_a_timelike_killing_direction
#print axioms EMClassification.Tod4.actualGraph_close_original_metrics_pay_a_common_stationary_pressure_chord_on_the_same_future_side
