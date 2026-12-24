import C30RSeatEndsPointwiseFiniteOriginalStationaryTimesOnACompactAngularNormalTubeGiveOneUniformIntervalOfGenuineBoostTimesWithoutAssumingBoundedSectionHeightR2
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
local notation "Ω" => (ℝ×ℝ)
/-- On a boost line the two positive normal coordinates are monotone in
opposite directions. Both being inside at the two ends keeps the whole
real flight inside, regardless of the size of the logarithmic time. -/
theorem a_uniform_short_physical_boost_law_in_one_fixed_positive_rectangle_gives_the_same_original_stationary_action_at_every_time_whose_two_ends_lie_in_that_rectangle
    {C M:Type*}(φ:StationaryFlow M)(P:StationaryFlow C)(J:Ω×C→M)(κ d h:ℝ)(hp:0<h)
    (short:∀s:ℝ,|s|<h→∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
       φ.eval s (J (n,y))=J (clockedOriginalNormalMove κ s n,P.eval s y)):
    ∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
      φ.eval s (J (n,y))=J (clockedOriginalNormalMove κ s n,P.eval s y):=by
  intro s n nIn eIn y
  obtain ⟨N,large⟩:=exists_nat_gt (|s|/h)
  have Np:0<(N:ℝ):=(div_nonneg (abs_nonneg s) hp.le).trans_lt large
  let q:=s/(N:ℝ)
  have small:|q|<h:=by change |s/(N:ℝ)|<h;rw [abs_div,abs_of_pos Np];exact (div_lt_iff₀ Np).mpr (by linarith [(div_lt_iff₀ hp).mp large])
  have finish:(N:ℝ)*q=s:=by dsimp only [q];field_simp [Np.ne']
  have coord(v t z:ℝ)(tp:0≤t)(to1:t≤1)(zp:0<z)(a:z<d)(b:Real.exp v*z<d):Real.exp (v*t)*z<d:=by
    by_cases vv:0≤v
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right vv to1)) zp.le).trans_lt b
    · have le:Real.exp (v*t)≤1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge vv) tp)
      exact (mul_le_mul_of_nonneg_right le zp.le).trans_lt (by simpa using a)
  have stay(i:ℕ)(ii:i≤N):clockedOriginalNormalMove κ ((i:ℝ)*q) n∈truePositiveNormalSquare d:=by
    let j:=(i:ℝ)/(N:ℝ)
    have jp:0≤j:=div_nonneg (Nat.cast_nonneg i) Np.le
    have j1:j≤1:=by apply (div_le_iff₀ Np).mpr;simpa only [one_mul] using (show (i:ℝ)≤N by exact_mod_cast ii)
    have ka:κ*((i:ℝ)*q)=(κ*s)*j:=by dsimp [j,q];ring
    have kb:-(κ*((i:ℝ)*q))=(-(κ*s))*j:=by rw [ka];ring
    change (0<Real.exp (κ*((i:ℝ)*q))*n.1 ∧ Real.exp (κ*((i:ℝ)*q))*n.1<d) ∧ (0<Real.exp (-(κ*((i:ℝ)*q)))*n.2 ∧ Real.exp (-(κ*((i:ℝ)*q)))*n.2<d)
    rw [ka,show -(κ*s*j)=-(κ*s)*j by ring]
    exact ⟨⟨mul_pos (Real.exp_pos _) nIn.1.1,coord _ _ _ jp j1 nIn.1.1 nIn.1.2 eIn.1.2⟩,
      ⟨mul_pos (Real.exp_pos _) nIn.2.1,coord _ _ _ jp j1 nIn.2.1 nIn.2.2 eIn.2.2⟩⟩
  have move(i:ℕ)(ii:i≤N):φ.eval ((i:ℝ)*q) (J (n,y))=J (clockedOriginalNormalMove κ ((i:ℝ)*q) n,P.eval ((i:ℝ)*q) y):=by
    induction i with
    | zero=>simp only [Nat.cast_zero,zero_mul,φ.zero,P.zero,clockedOriginalNormalMove_zero]
    | succ i ih=>
      have i':i≤N:=(Nat.le_succ i).trans ii
      have tm:((i+1:ℕ):ℝ)*q=q+(i:ℝ)*q:=by push_cast;ring
      have last:clockedOriginalNormalMove κ q (clockedOriginalNormalMove κ ((i:ℝ)*q) n)∈truePositiveNormalSquare d:=by rw [←clockedOriginalNormalMove_add,←tm];exact stay _ ii
      rw [tm,φ.add,ih i',clockedOriginalNormalMove_add,P.add]
      exact short q small _ (stay i i') last _
  simpa only [finish] using move N le_rfl
/-- Every positive actual event which fits in the same original tube is
the translated point on its precise balanced reference circle.  The
label is flowed back, not frozen artificially at a nonfixed angular point. -/
theorem every_positive_normal_event_in_the_common_small_open_tube_is_the_stationary_translate_of_its_own_balanced_reference_point_with_the_exact_product_radius
    {C M:Type*}(φ:StationaryFlow M)(P:StationaryFlow C)(J:Ω×C→M)(κ d h:ℝ)(kp:0<κ)(hp:0<h)
    (short:∀s:ℝ,|s|<h→∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
       φ.eval s (J (n,y))=J (clockedOriginalNormalMove κ s n,P.eval s y)):
    ∀n∈truePositiveNormalSquare d,∀y:C,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
      0<r ∧ r<d ∧ J (n,y)=φ.eval t (J ((r,r),P.eval (-t) y)):=by
  intro n Z y r t
  have rp:0<r:=Real.sqrt_pos.mpr (mul_pos Z.1.1 Z.2.1)
  have sq:r^2=n.1*n.2:=Real.sq_sqrt (mul_nonneg Z.1.1.le Z.2.1.le)
  have dp:0<d:=Z.1.1.trans Z.1.2
  have prod:n.1*n.2<d*d:=(mul_lt_mul_of_pos_right Z.1.2 Z.2.1).trans (mul_lt_mul_of_pos_left Z.2.2 dp)
  have rd:r<d:=by nlinarith
  have e:Real.exp (κ*t)=n.1/r:=by change Real.exp (κ*(Real.log (n.1/r)/κ))=_;rw [show κ*(Real.log (n.1/r)/κ)=Real.log (n.1/r) by field_simp [kp.ne'],Real.exp_log (div_pos Z.1.1 rp)]
  have nr:clockedOriginalNormalMove κ t (r,r)=n:=by
    apply Prod.ext
    · change Real.exp (κ*t)*r=n.1;rw [e];field_simp [rp.ne']
    · change Real.exp (-(κ*t))*r=n.2;rw [Real.exp_neg,e];field_simp [rp.ne',Z.1.1.ne'];nlinarith
  have yr:P.eval t (P.eval (-t) y)=y:=by rw [←P.add,add_neg_cancel,P.zero]
  have id:=a_uniform_short_physical_boost_law_in_one_fixed_positive_rectangle_gives_the_same_original_stationary_action_at_every_time_whose_two_ends_lie_in_that_rectangle φ P J κ d h hp short t (r,r) ⟨⟨rp,rd⟩,rp,rd⟩ (nr.symm ▸ Z) (P.eval (-t) y)
  rw [nr,yr] at id
  exact ⟨rp,rd,id.symm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_uniform_short_physical_boost_law_in_one_fixed_positive_rectangle_gives_the_same_original_stationary_action_at_every_time_whose_two_ends_lie_in_that_rectangle
#print axioms EMClassification.C30RSeatEnds.every_positive_normal_event_in_the_common_small_open_tube_is_the_stationary_translate_of_its_own_balanced_reference_point_with_the_exact_product_radius
