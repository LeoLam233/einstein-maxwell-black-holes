import C30RSeatSpin.OriginalPhysicalTheSameRealAngularOverlapQuaternionsGiveOneContinuousNativePhysicalSpinTransition

/-! The actual local unit-angle parametrizations of one measured
angular family produce the full compatible physical Spin comparisons,
not just pairwise lifts. The triple law is read from the common
physical frame comparisons and the same global odd rotation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Topology PairedGeometry
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

theorem the_two_physical_angle_block_comparisons_multiply_in_the_same_normal_direction
    (a b c d : ℝ) :
    actualNativeStableAngleBlock a b*actualNativeStableAngleBlock c d =
      actualNativeStableAngleBlock (a*c-b*d) (b*c+a*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualNativeStableAngleBlock,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.vecHead,Matrix.vecTail] <;> ring

theorem the_true_normal_fixed_by_an_oriented_orthonormal_frame_comparison_leaves_exactly_its_own_unit_angle_block
    (R : SpinRealMatrix) (o : R.transpose*R=1) (d : R.det=1)
    (fixed : ∀i,R i 0=(1:SpinRealMatrix) i 0) :
    (R 1 1)^2+(R 2 1)^2=1 ∧
      R=actualNativeStableAngleBlock (R 1 1) (R 2 1) := by
  have row (j : Ix3) : R 0 j=(1:SpinRealMatrix) 0 j := by
    have e := congrArg (fun M : SpinRealMatrix=>M 0 j) o
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,fixed,Matrix.one_apply] at e
    norm_num at e ⊢
    exact e
  let a := R 1 1
  let b := R 2 1
  let c := R 1 2
  let e := R 2 2
  have unit : a^2+b^2=1 := by
    have q := congrArg (fun M : SpinRealMatrix=>M 1 1) o
    norm_num [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,row,Matrix.one_apply] at q
    nlinarith only [q]
  have orth : a*c+b*e=0 := by
    have q := congrArg (fun M : SpinRealMatrix=>M 1 2) o
    simpa [a,b,c,e,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,row,Matrix.one_apply] using q
  have det : a*e-b*c=1 := by
    have t : a*e-c*b=1 := by
      simpa [a,b,c,e,Matrix.det_fin_three,row,fixed,Matrix.one_apply] using d
    simpa only [mul_comm c b] using t
  have ab₁ : c= -b := by
    calc
      _=(a^2+b^2)*c := by rw [unit,one_mul]
      _=a*(a*c+b*e)-b*(a*e-b*c) := by ring
      _=_ := by rw [orth,det]; ring
  have ab₂ : e=a := by
    calc
      _=(a^2+b^2)*e := by rw [unit,one_mul]
      _=b*(a*c+b*e)+a*(a*e-b*c) := by ring
      _=_ := by rw [orth,det]; ring
  refine ⟨unit,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualNativeStableAngleBlock,Matrix.vecHead,Matrix.vecTail,row,fixed,Matrix.one_apply] <;>
    first | exact ab₁ | exact ab₂

theorem the_same_actual_local_angular_frame_roster_has_one_continuous_unit_spin_cocycle_for_its_true_plane_rotations
    {X Z I : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (phaseFlip : Z→Z) (R : C(Z,SpinRealMatrix))
    (SO : ∀z,(R z).transpose*R z=1 ∧ (R z).det=1)
    (odd : ∀ z,R (phaseFlip z)=R z*actualSpinCoverDiagonal 1)
    (U : I→Set X) (ct : ∀i,ContractibleSpace ↥(U i))
    (lp : ∀i,LocallyPathConnectedSpace ↥(U i)) (base : ∀i,↥(U i))
    (F : ∀i,C(↥(U i)×ℝ,Z))
    (half : ∀i x t,F i (x,t+1)=phaseFlip (F i (x,t)))
    (c s : ∀ i j,C(↥(U i∩U j),ℝ))
    (unit : ∀i j x,c i j x^2+s i j x^2=1)
    (column : ∀i j (x : ↥(U i∩U j)) u,
      Real.cos (Real.pi*u)=c i j x→Real.sin (Real.pi*u)=s i j x→
      ∀t,F i (⟨x.val,x.property.1⟩,u+t)=F j (⟨x.val,x.property.2⟩,t))
    (cycle : ∀ i j k x (hi : x∈U i) (hj : x∈U j) (hk : x∈U k),
      actualNativeStableAngleBlock (c i j ⟨x,hi,hj⟩) (s i j ⟨x,hi,hj⟩) *
        actualNativeStableAngleBlock (c j k ⟨x,hj,hk⟩) (s j k ⟨x,hj,hk⟩) =
        actualNativeStableAngleBlock (c i k ⟨x,hi,hk⟩) (s i k ⟨x,hi,hk⟩)) :
    ∃ L : ∀i j,C(↥(U i∩U j),NativeSpinQuaternion),
      (∀i j x,nativeSpinQNorm (L i j x)=1 ∧
        nativeSpinQMatrix (L i j x)=actualNativeStableAngleBlock (c i j x) (s i j x)) ∧
      ∀ i j k x (hi : x∈U i) (hj : x∈U j) (hk : x∈U k),
        nativeSpinQProduct (L i j ⟨x,hi,hj⟩) (L j k ⟨x,hj,hk⟩) = L i k ⟨x,hi,hk⟩ := by
  classical
  have each (i : I) : ∃ Q : C(↥(U i)×ℝ,NativeSpinQuaternion),
      (∀x,nativeSpinQNorm (Q x)=1 ∧ nativeSpinQMatrix (Q x)=R (F i x)) ∧
      ∀x t,Q (x,t+2)= -Q (x,t) := by
    letI := ct i
    letI := lp i
    let b : ↥(U i)×ℝ := (base i,0)
    obtain ⟨q,hq,mq⟩ := one_actual_oriented_physical_rotation_has_a_unit_quaternion (R (F i b)) (SO _).1 (SO _).2
    obtain ⟨Q,_,reads,flip⟩ :=
      each_actual_simply_connected_angular_room_has_one_quaternion_over_all_its_base_points_and_the_whole_angle_line_with_the_same_odd_return
        phaseFlip R SO odd (F i) (half i) (base i) q hq mq
    exact ⟨Q,reads,flip⟩
  choose Q normQ oddQ using each
  have pair (i j : I) : ∃ (r : ↥(U i∩U j)→ℝ) (L : C(↥(U i∩U j),NativeSpinQuaternion)),
      (∀x,Real.cos (Real.pi*r x)=c i j x ∧ Real.sin (Real.pi*r x)=s i j x ∧
        ∀t,Q i (⟨x.val,x.property.1⟩,r x+t)=Q j (⟨x.val,x.property.2⟩,t)) ∧
      ∀x,L x=actualNativeStableHalfAngle (r x) ∧ nativeSpinQNorm (L x)=1 ∧
        nativeSpinQMatrix (L x)=actualNativeStableAngleBlock (c i j x) (s i j x) := by
    let W := ↥(U i∩U j)
    let a : C(W×ℝ,↥(U i)×ℝ) := ⟨fun x=>(⟨x.1.val,x.1.property.1⟩,x.2),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
    let b : C(W×ℝ,↥(U j)×ℝ) := ⟨fun x=>(⟨x.1.val,x.1.property.2⟩,x.2),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
    exact the_same_two_actual_angular_quaternion_gauges_select_one_continuous_physical_spin_comparison_on_their_entire_overlap
      (c i j) (s i j) (unit i j) (R.comp ((F i).comp a)) (R.comp ((F j).comp b))
      ((Q i).comp a) ((Q j).comp b) (fun t=>SO (F j (b t)))
      (fun t=>normQ i (a t)) (fun t=>normQ j (b t))
      (fun x t=>oddQ i (a (x,0)).1 t)
      (fun x u hc hs t=>congrArg R (column i j x u hc hs t))
  choose r L pRead lRead using pair
  refine ⟨L,fun i j x=>(lRead i j x).2,?_⟩
  intro i j k x hi hj hk
  let xij : ↥(U i∩U j) := ⟨x,hi,hj⟩
  let xjk : ↥(U j∩U k) := ⟨x,hj,hk⟩
  let xik : ↥(U i∩U k) := ⟨x,hi,hk⟩
  let a := r i j xij
  let b := r j k xjk
  let c₀ := r i k xik
  have blocks := cycle i j k x hi hj hk
  change actualNativeStableAngleBlock (c i j xij) (s i j xij)*
    actualNativeStableAngleBlock (c j k xjk) (s j k xjk)=
    actualNativeStableAngleBlock (c i k xik) (s i k xik) at blocks
  rw [←(pRead i j xij).1,←(pRead i j xij).2.1,←(pRead j k xjk).1,←(pRead j k xjk).2.1,
    ←(pRead i k xik).1,←(pRead i k xik).2.1,
    the_two_physical_angle_block_comparisons_multiply_in_the_same_normal_direction] at blocks
  have ec : Real.cos (Real.pi*(a+b))=Real.cos (Real.pi*c₀) := by
    have e := congrArg (fun M : SpinRealMatrix=>M 1 1) blocks
    rw [mul_add,Real.cos_add]
    exact e
  have es : Real.sin (Real.pi*(a+b))=Real.sin (Real.pi*c₀) := by
    have e := congrArg (fun M : SpinRealMatrix=>M 2 1) blocks
    rw [mul_add,Real.sin_add]
    exact e
  obtain ⟨n,hn⟩ := the_actual_cosine_and_sine_rows_of_one_physical_turn_determine_its_real_phase_modulo_exactly_one_full_turn
    (a+b) c₀ ec es
  have qq : Q i (⟨x,hi⟩,a+b)=Q i (⟨x,hi⟩,c₀) := by
    have u := (pRead i j xij).2.2 b
    have v := (pRead j k xjk).2.2 0
    have w := (pRead i k xik).2.2 0
    rw [add_zero] at v w
    exact u.trans (v.trans w.symm)
  obtain ⟨m,hm⟩ := the_same_physical_quaternion_return_distinguishes_even_from_odd_integral_angular_turns
    (fun t=>Q i (⟨x,hi⟩,t)) (fun t=>(normQ i (⟨x,hi⟩,t)).1) (oddQ i ⟨x,hi⟩)
      (a+b) c₀ n hn qq
  change nativeSpinQProduct (L i j xij) (L j k xjk)=L i k xik
  rw [(lRead i j xij).1,(lRead j k xjk).1,(lRead i k xik).1,actual_native_stable_half_angle_composes_in_the_same_physical_normal_axis]
  change actualNativeStableHalfAngle (a+b)=actualNativeStableHalfAngle c₀
  rw [hm,mul_comm (4:ℝ)]
  exact (actual_native_stable_half_angle_owns_its_exact_double_period.int_mul m) c₀

#print axioms the_true_normal_fixed_by_an_oriented_orthonormal_frame_comparison_leaves_exactly_its_own_unit_angle_block
#print axioms the_same_actual_local_angular_frame_roster_has_one_continuous_unit_spin_cocycle_for_its_true_plane_rotations
end
end EMClassification.Tod3.SpinClifford
