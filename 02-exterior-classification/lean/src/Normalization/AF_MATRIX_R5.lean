import INPUT_FOUNDATION
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Real estimates of the actual original initial-end tensors, at one
radius and all specified component/derivative orders together. -/
namespace EMClassification
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 2600000

theorem original_AFFalloff_one_coefficient {R α : ℝ} {h K : SpatialCov2}
    (A : AFFalloff R α h K) :
    ∃ C>0,∀ X : SpaceModel,R<‖X‖→0<‖X‖→
      (∀ i j n,n≤2→‖iteratedFDeriv ℝ n (fun x=>h x i j-(if i=j then 1 else 0)) X‖≤
        C*‖X‖^(-α-(n:ℝ))) ∧
      (∀ i j n,n≤1→‖iteratedFDeriv ℝ n (fun x=>K x i j) X‖≤
        C*‖X‖^(-(1+α)-(n:ℝ))) := by
  choose a pa ha using A.2.1
  choose b pb hb using A.2.2
  let C : ℝ := 1+∑ i:Ix3,∑j:Ix3,(a i j+b i j)
  have pos : 0<C := by
    unfold C
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>
      Finset.sum_nonneg (fun j _=>add_nonneg (pa i j).le (pb i j).le)))
  have u (i j : Ix3) : a i j+b i j≤C := by
    have h₁ : a i j+b i j≤∑ l:Ix3,(a i l+b i l) :=
      Finset.single_le_sum (fun l _=>add_nonneg (pa i l).le (pb i l).le) (Finset.mem_univ j)
    have h₂ : (∑l:Ix3,(a i l+b i l))≤∑k:Ix3,∑l:Ix3,(a k l+b k l) :=
      Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>add_nonneg (pa k l).le (pb k l).le)) (Finset.mem_univ i)
    unfold C
    linarith only [h₁,h₂]
  refine ⟨C,pos,fun X hx px=>⟨?_,?_⟩⟩
  · intro i j n hn
    exact (ha i j X hx n hn).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (pb i j).le).trans (u i j)) (Real.rpow_nonneg px.le _))
  · intro i j n hn
    exact (hb i j X hx n hn).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (pa i j).le).trans (u i j)) (Real.rpow_nonneg px.le _))

theorem original_af_small_matrix_coercive (m : Matrix Ix3 Ix3 ℝ)
    (h : ∀ i j,|m i j-(if i=j then 1 else 0)|≤1/6) (v : Ix3→ℝ) :
    (1/2)*(∑i,(v i)^2)≤∑i,∑j,m i j*v i*v j := by
  let E (i j : Ix3) := m i j-(if i=j then 1 else 0)
  let S := ∑ i,(v i)^2
  have one (i j : Ix3) : |E i j*v i*v j|≤((v i)^2+(v j)^2)/12 := by
    have a : |E i j| *|v i| *|v j|≤(1/6)*|v i| *|v j| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)) (abs_nonneg _)
    have b := sq_nonneg (|v i|-|v j|)
    rw [abs_mul,abs_mul]
    nlinarith only [a,b,sq_abs (v i),sq_abs (v j)]
  have eq : (∑i,∑j,m i j*v i*v j)-S=∑i,∑j,E i j*v i*v j := by
    have I : (∑i:Ix3,∑j:Ix3,(if i=j then 1 else (0:ℝ))*v i*v j)=S := by
      unfold S
      simp [ite_mul,pow_two]
    have H (i j : Ix3) :
        E i j*v i*v j=m i j*v i*v j-(if i=j then 1 else (0:ℝ))*v i*v j := by unfold E;ring
    simp_rw [H,Finset.sum_sub_distrib,I]
  have bound : |(∑i,∑j,m i j*v i*v j)-S|≤S/2 := by
    rw [eq]
    calc
      _ ≤∑i,|∑j,E i j*v i*v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤∑i,∑j,|E i j*v i*v j| := Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
      _ ≤∑i,∑j,((v i)^2+(v j)^2)/12 :=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>one i j))
      _ = S/2 := by
        simp_rw [add_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat,←Finset.sum_div,←Finset.mul_sum]
        unfold S
        try simp only [←Finset.sum_div]
        ring
  have q := (abs_le.mp bound).1
  change (1/2)*S≤_
  linarith only [q]

theorem original_af_uniform_far_spacelike_matrix {R α : ℝ} {h K : SpatialCov2}
    (A : AFFalloff R α h K) :
    ∃ R'≥max R 1,∀ X : SpaceModel,R'<‖X‖→
      (∀i j,|h X i j-(if i=j then 1 else 0)|≤1/6) ∧
      ∀v : Ix3→ℝ,(1/2)*(∑i,(v i)^2)≤∑i,∑j,h X i j*v i*v j := by
  obtain ⟨C,_,F⟩ := original_AFFalloff_one_coefficient A
  have D : Tendsto (fun r:ℝ=>C*r^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (_root_.tendsto_rpow_neg_atTop A.1)
  have Q : ∀ᶠ r:ℝ in atTop,C*r^(-α)<1/6 :=
    D.eventually (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)∈Iio (1/6:ℝ)))
  obtain ⟨r,hr⟩ := eventually_atTop.1 Q
  refine ⟨max (max R 1) r,le_max_left _ _,fun X hx=>?_⟩
  have h₁ : R<‖X‖ := (le_max_left R 1).trans_lt ((le_max_left _ r).trans_lt hx)
  have h₂ : 0<‖X‖ := zero_lt_one.trans ((le_max_right R 1).trans_lt ((le_max_left _ r).trans_lt hx))
  have h₃ (i j : Ix3) : |h X i j-(if i=j then 1 else 0)|≤1/6 := by
    have K := (F X h₁ h₂).1 i j 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at K
    simp only [Nat.cast_zero,sub_zero,Real.norm_eq_abs] at K
    exact K.trans (hr _ ((le_max_right _ r).trans hx.le)).le
  exact ⟨h₃,original_af_small_matrix_coercive _ h₃⟩

end
end EMClassification
#print axioms EMClassification.original_AFFalloff_one_coefficient
#print axioms EMClassification.original_af_small_matrix_coercive
#print axioms EMClassification.original_af_uniform_far_spacelike_matrix
