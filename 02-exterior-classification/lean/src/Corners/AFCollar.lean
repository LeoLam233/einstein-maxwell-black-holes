import C30RSeat03AFMatrix

open Set Filter Function Metric Matrix MeasureTheory
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Away from the reference sphere the physical logarithmic weight is dominated
by 1/r, but the sharper weight is retained for the actual source. -/
theorem c30r_outer_log_weight_bounds (x : SpaceModel) (hx : 1 < ‖x‖) :
    0 ≤ actualOuterGraphShiftL2Majorant x ∧ actualOuterGraphShiftL2Majorant x ≤ 1/‖x‖ := by
  have hx0 : 0<‖x‖ := zero_lt_one.trans hx
  rw [actualOuterGraphShiftL2Majorant,indicator_of_mem (show x∈{x : SpaceModel | 1<‖x‖} from hx)]
  have rp : ‖x‖ ^ (-2:ℝ) = (‖x‖^2)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_num
  have log := Real.log_le_sub_one_of_pos hx0
  rw [rp]
  refine ⟨mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.log_nonneg hx.le),?_⟩
  calc
    _ ≤ (‖x‖^2)⁻¹*‖x‖ := mul_le_mul_of_nonneg_left (by linarith only [log]) (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by field_simp

/-- A family with the covariant two-rate AF falloff in standard units of C30R
(7.1) has a *single* sufficiently large reference radius, uniform in all family,
graph and truncation labels. The true inverse shift retains the square-integrable
logarithmic decay; no inverse bound or cone inequality is an input. -/
theorem c30r_covariant_family_falloff_pays_real_outer_collar
    {I : Type*} (g : I → SpaceModel → Matrix Ix4 Ix4 ℝ)
    (L K r0 : ℝ) (hL : 0≤L) (hK : 0≤K)
    (sym : ∀ t x,(g t x).transpose=g t x)
    (fall : ∀ t x,r0<‖x‖ →
      |g t x 0 0+1|≤L/‖x‖ ∧
      (∀ i j : Ix3,|g t x i.succ j.succ-(if i=j then (1:ℝ) else 0)|≤L/‖x‖) ∧
      (∀ i : Ix3,|g t x i.succ 0|≤K*actualOuterGraphShiftL2Majorant x)) :
    ∃ R₀>max r0 1, ∀ t x,R₀≤‖x‖ →
      let G := g t x
      let q := G⁻¹
      G.det<0 ∧ q.transpose=q ∧
      (1/2:ℝ)≤Real.sqrt (-G.det) ∧ Real.sqrt (-G.det)≤2 ∧
      0 < -q 0 0 ∧ -q 0 0≤2 ∧ (1/2:ℝ)≤Real.sqrt (-q 0 0) ∧
      (∀ i : Ix3,|q i.succ 0|≤12*K*actualOuterGraphShiftL2Majorant x) ∧
      ∀ p : SpaceModel,
        |-(∑ i : Ix3,q i.succ 0*p i)|≤3*‖p‖ ∧
        (1/2:ℝ)*‖p‖^2≤∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*p i*p j := by
  obtain ⟨ε,ep,near⟩ := c30r_covariant_AF_flat_neighborhood
  let R₀ := max (max r0 1) ((L+K)/ε) + 1
  have Rbig : max r0 1<R₀ := by
    dsimp only [R₀]; linarith only [le_max_left (max r0 1) ((L+K)/ε)]
  refine ⟨R₀,Rbig,?_⟩
  intro t x hR G q
  have r1 := ((le_max_right r0 1).trans_lt Rbig).trans_le hR
  have rx := ((le_max_left r0 1).trans_lt Rbig).trans_le hR
  have pos : 0<‖x‖ := zero_lt_one.trans r1
  have small : (L+K)/‖x‖ ≤ ε := by
    apply (div_le_iff₀ pos).mpr
    have h : (L+K)/ε≤‖x‖ := by
      refine le_trans ?_ hR
      dsimp only [R₀]; linarith only [le_max_right (max r0 1) ((L+K)/ε)]
    simpa only [mul_comm] using (div_le_iff₀ ep).mp h
  have lsmall : L/‖x‖≤ε := (div_le_div_of_nonneg_right (by linarith only [hK]) pos.le).trans small
  have ksmall : K*actualOuterGraphShiftL2Majorant x≤ε := by
    calc
      _ ≤ K*(1/‖x‖) := mul_le_mul_of_nonneg_left (c30r_outer_log_weight_bounds x r1).2 hK
      _ = K / ‖x‖ := by ring
      _ ≤ (L+K)/‖x‖ := div_le_div_of_nonneg_right (by linarith only [hL]) pos.le
      _ ≤ _ := small
  obtain ⟨tt,ss,st⟩ := fall t x rx
  have sy : G.transpose=G := sym t x
  have one (i j : Ix4) : |G i j-c30rAFMinkowski i j|≤ε := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [c30rAFMinkowski] using tt.trans lsmall
      | succ j =>
        have e : G 0 j.succ=G j.succ 0 := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j.succ 0) sy
        simpa [c30rAFMinkowski,e,Matrix.diagonal_apply,(Fin.succ_ne_zero j).symm] using (st j).trans ksmall
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [c30rAFMinkowski,Matrix.diagonal_apply] using (st i).trans ksmall
      | succ j => simpa [c30rAFMinkowski,Matrix.diagonal_apply] using (ss i j).trans lsmall
  have dst : dist (fun i j => G i j) (fun i j => c30rAFMinkowski i j)≤ε :=
    (dist_pi_le_iff ep.le).mpr (fun i=>(dist_pi_le_iff ep.le).mpr
      (fun j=>by rw [Real.dist_eq]; exact one i j))
  obtain ⟨hd,ht,hq⟩ := near G dst
  have D : G.det<0 := lt_trans hd.2 (by norm_num)
  have qs : q.transpose=q := by change (G⁻¹).transpose=G⁻¹; rw [Matrix.transpose_nonsing_inv,sy]
  have q00 : |q 0 0+1|<1/6 := by simpa [c30rAFMinkowski,q] using hq 0 0
  have q00bound := abs_lt.mp q00
  have mdet := Real.sq_sqrt (neg_nonneg.mpr D.le)
  have qneg : 0 < -q 0 0 := by linarith only [q00bound.2]
  have mtt := Real.sq_sqrt qneg.le
  have S (i j : Ix3) : |q i.succ j.succ-(if i=j then (1:ℝ) else 0)|≤1/6 := by
    simpa [c30rAFMinkowski,Matrix.diagonal_apply,q] using (hq i.succ j.succ).le
  have absS (i j : Ix3) : |q i.succ j.succ| ≤ 2 := by
    have H := abs_le.mp (S i j)
    split_ifs at H <;> exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩
  have fast := c30r_covariant_mixed_column_retains_fast_decay G D.ne ht absS
    (K*actualOuterGraphShiftL2Majorant x) (mul_nonneg hK (c30r_outer_log_weight_bounds x r1).1) st
  have slow (i : Ix3) : |q i.succ 0|≤1 := by
    have I : |q i.succ 0|<1/6 := by simpa [c30rAFMinkowski,Matrix.diagonal_apply,q] using hq i.succ 0
    exact I.le.trans (by norm_num)
  refine ⟨D,qs,?_,?_,qneg,?_,?_,?_,?_⟩
  · nlinarith only [hd.2,mdet,Real.sqrt_nonneg (-G.det)]
  · nlinarith only [hd.1,mdet,Real.sqrt_nonneg (-G.det)]
  · linarith only [q00bound.1]
  · nlinarith only [q00bound.2,mtt,Real.sqrt_nonneg (-q 0 0)]
  · intro i; simpa only [mul_assoc] using fast i
  · intro p
    constructor
    · rw [abs_neg]
      calc
        _ ≤ ∑ i : Ix3, |q i.succ 0*p i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Ix3, ‖p‖ := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul,←one_mul ‖p‖]
          exact mul_le_mul (slow i) (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i)
            (abs_nonneg _) zero_le_one)
        _ = _ := by simp
    · have eq : ‖p‖^2=∑ i : Ix3,(p i)^2 := by
        simpa only [Real.norm_eq_abs,sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Ix3 => ℝ) p)
      rw [eq]
      exact original_af_small_matrix_coercive (fun i j=>q i.succ j.succ) S (fun i=>p i)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_covariant_family_falloff_pays_real_outer_collar
