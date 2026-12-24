import C30RSeatEndsTheUniformAllParameterPhysicalSharpTensorRemainderAndTimelikeStationaryModelGiveOneInverseClockMarginOnEachCompactExtremeLaunchRoom
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix Tod3.ChartCovariance Tod3.StationaryRicci Tod4
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem actual_eval_error_in_its_own_moving_line (F G:Matrix Ix4 Ix4 ℝ)(V:Ix4→ℝ)(b d:ℝ)(bp:0≤b)(dp:0≤d)
 (price:∀i j:Ix4,|F i j-G i j|≤b)(leg:∀i:Ix4,|V i|≤d):
 |frameTwoEval F V V-frameTwoEval G V V|≤16*b*d^2:=by
 let L:=F-G
 have eq:frameTwoEval F V V-frameTwoEval G V V=frameTwoEval L V V:=by
   unfold frameTwoEval L
   rw [Matrix.sub_mulVec,dotProduct_sub]
 rw [eq]
 change |∑i:Ix4,V i*(∑j:Ix4,L i j*V j)|≤_
 have a(i j:Ix4):|L i j*V j|≤b*d:=by rw [abs_mul];exact mul_le_mul (price i j) (leg _) (abs_nonneg _) bp
 have row(i:Ix4):|∑j:Ix4,L i j*V j|≤4*(b*d):=by
   exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _=>a i j)).trans_eq (by simp))
 calc
   _≤∑i:Ix4,|V i*(∑j:Ix4,L i j*V j)|:=Finset.abs_sum_le_sum_abs _ _
   _≤∑_i:Ix4,d*(4*(b*d)):=by
     refine Finset.sum_le_sum (fun i _=>?_);rw [abs_mul];exact mul_le_mul (leg i) (row i) (abs_nonneg _) dp
   _=_:=by simp;ring

/-- Time is unbounded. One compact parameter/angle set and the same
four-vector are used for the error rate and a strictly timelike gap. -/
theorem the_full_sixteen_actual_metric_errors_on_an_original_compact_launch_pay_both_the_linear_error_and_uniform_strict_gap_for_its_own_moving_timelike_direction
 {X:Type*}[TopologicalSpace X](K:Set X)(kc:IsCompact K)
 (f:X→Matrix Ix4 Ix4 ℝ)(F:ℝ→ℝ→X→Matrix Ix4 Ix4 ℝ)(V:X→Ix4→ℝ)
 (smoothF:ContinuousOn f K)(smoothV:ContinuousOn V K)(neg:∀x∈K,frameTwoEval (f x) (V x) (V x)<0)
 (δ:ℝ)(dp:0<δ)(rate:∀i j:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀t:ℝ,∀x∈K,|F ε t x i j-f x i j|≤B*ε):
 ∃L≥0,∃m>0,∃η>0,η≤δ ∧ ∀ε∈Ioo (0:ℝ) η,∀t:ℝ,∀x∈K,
 |frameTwoEval (F ε t x) (V x) (V x)-frameTwoEval (f x) (V x) (V x)|≤L*ε ∧
 frameTwoEval (F ε t x) (V x) (V x)≤ -m:=by
 classical
 by_cases n:K.Nonempty
 · let val:=fun x=>frameTwoEval (f x) (V x) (V x)
   have vc:ContinuousOn val K:=by
     unfold val frameTwoEval dotProduct Matrix.mulVec
     have ff(i j:Ix4):ContinuousOn (fun x=>f x i j) K:=by
       have a:Continuous (fun m:Matrix Ix4 Ix4 ℝ=>m i):=continuous_apply i
       have b:Continuous (fun m:Ix4→ℝ=>m j):=continuous_apply j
       exact b.comp_continuousOn (a.comp_continuousOn smoothF)
     have v(i:Ix4):ContinuousOn (fun x=>V x i) K:=(continuous_apply i).comp_continuousOn smoothV
     exact continuousOn_finset_sum _ (fun i _=>(v i).mul (continuousOn_finset_sum _ (fun j _=>(ff i j).mul (v j))))
   obtain ⟨x₀,h₀,worst⟩:=kc.exists_isMaxOn n vc
   obtain ⟨x₁,_,bound⟩:=kc.exists_isMaxOn n smoothV.norm
   let b:=‖V x₁‖
   have bp:0≤b:=norm_nonneg _
   have leg(x:X)(live:x∈K)(i:Ix4):|V x i|≤b:=((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans (bound live)
   choose B B0 cap using rate
   let J:=∑i:Ix4,∑j:Ix4,B i j
   have J0:0≤J:=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>B0 i j
   have Bmax(i j:Ix4):B i j≤J:=(Finset.single_le_sum (fun k _=>B0 i k) (Finset.mem_univ j)).trans (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun h _=>B0 k h)) (Finset.mem_univ i))
   let L:=16*J*b^2
   let m:= -(val x₀)/2
   have L0:0≤L:=by dsimp only [L];positivity
   have mp:0<m:=half_pos (neg_pos.mpr (neg x₀ h₀))
   have pos:0<1+L:=by linarith only [L0]
   refine ⟨L,L0,m,mp,min δ (m/(1+L)),lt_min dp (div_pos mp pos),min_le_left _ _,?_⟩
   intro ε er t x hx
   have old:ε∈Ioo (0:ℝ) δ:=⟨er.1,er.2.trans_le (min_le_left _ _)⟩
   have estimate:=actual_eval_error_in_its_own_moving_line (F ε t x) (f x) (V x) (J*ε) b (mul_nonneg J0 er.1.le) bp (fun i j=>(cap i j ε old t x hx).trans (mul_le_mul_of_nonneg_right (Bmax i j) er.1.le)) (leg x hx)
   have price:|frameTwoEval (F ε t x) (V x) (V x)-val x|≤L*ε:=estimate.trans_eq (by dsimp only [L];ring)
   have small:ε*(1+L)<m:=(lt_div_iff₀ pos).mp (er.2.trans_le (min_le_right _ _))
   have a:=le_of_abs_le price
   refine ⟨price,?_⟩
   have ref:val x≤val x₀:=worst hx
   dsimp only [m] at small ⊢
   nlinarith only [a,ref,small,er.1]
 · exact ⟨0,le_rfl,1,one_pos,δ,dp,le_rfl,fun _ _ _ x hx=>False.elim (n ⟨x,hx⟩)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_sixteen_actual_metric_errors_on_an_original_compact_launch_pay_both_the_linear_error_and_uniform_strict_gap_for_its_own_moving_timelike_direction
