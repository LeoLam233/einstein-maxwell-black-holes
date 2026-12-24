import TOD2_ANY_END_KID_ACTUAL_NATIVE_LAPSE_SHIFT_UNIFORM_LIMIT_R4

/-! Raising a fixed Euclidean end covector by the same original
induced metric gives its exact pairing against every true dι leg,
and converges uniformly back to the fixed Euclidean vector. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def OriginalKIDEndContext.actualOriginalEndRaiseFixedCovector
    (Q:OriginalKIDEndContext (M:=M) (S:=S)) (v:E) (x:E) : E :=
  WithLp.toLp 2 (((Q.endMetric x)⁻¹) *ᵥ (fun i:Ix3=>v i))

theorem OriginalKIDEndContext.actual_original_fixed_covector_raise_reads_all_physical_legs
    (Q:OriginalKIDEndContext (M:=M) (S:=S)) (v:E) :
    ∃ R≥Q.R,∃ K>0,∀ x:E,R<‖x‖→
      let y:=Q.actualOriginalEndRaiseFixedCovector v x
      let p:=Q.selectedEnd.ι x
      let J:=mfderiv CutModel STModel Q.selectedEnd.ι x
      (∀ w:E,Q.raw.g p (J w) (J y)=∑ i:Ix3,w i*v i)∧
      ‖y-v‖≤K*‖x‖^(-Q.selectedEnd.exponent:ℝ) := by
  obtain ⟨R,R₀,Box⟩:=Q.norm_original_far_selected_chart_supply
  obtain ⟨A,A0,AF⟩:=original_AFFalloff_one_coefficient Q.selectedEnd.af
  refine ⟨R,(le_max_left _ _).trans R₀,1+54*A*‖v‖,by positivity,?_⟩
  intro x hx y p J
  let h:=Q.endMetric x
  let W:=‖x‖^(-Q.selectedEnd.exponent:ℝ)
  have Rfar : Q.R<‖x‖ := ((le_max_left _ _).trans R₀.le).trans_lt hx
  have rp : 0<‖x‖ := zero_lt_one.trans ((le_max_right _ _).trans R₀.le |>.trans_lt hx)
  obtain ⟨Oopen,xO,out,dom,inv,close⟩:=Box x hx
  let j:=Q.endMap p
  let G:=coordTensor Q.raw.g p
  let O:=anyEnd_normEndTailGerm Q p R
  have ps := dom x xO
  let geo:=Q.norm_original_cut_geometry_actual_germ p O Oopen out dom inv x xO
  have eq (i k:Ix3) : Q.raw.g p (J (endUnitAxis i)) (J (endUnitAxis k))=h i k := by
    have r := (geo.spatial i k)
    have eI (l:Ix3) : chartForward p p (J (endUnitAxis l))=fderiv ℝ j x (endUnitAxis l) :=
      Q.norm_original_GlobalFrame_written_exact p x Rfar ps l.succ
    have P := Q.raw.chartPair p ps (J (endUnitAxis i)) (J (endUnitAxis k))
    change chartB G (j x) (chartForward p p (J (endUnitAxis i))) (chartForward p p (J (endUnitAxis k)))=_ at P
    rw [eI,eI] at P
    exact P.symm.trans r.symm
  have invx:=inv x xO
  have exactY : h *ᵥ (fun i:Ix3=>y i)=(fun i:Ix3=>v i) := by
    change h *ᵥ (h⁻¹ *ᵥ (fun i:Ix3=>v i))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ invx,Matrix.one_mulVec]
  have Ha (i j:Ix3) : |h i j-(if i=j then 1 else 0)|≤A*W := by
    have B := (AF x (Q.beyond_original_radius.trans Rfar) rp).1 i j 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at B
    simpa only [Real.norm_eq_abs,Nat.cast_zero,sub_zero] using B
  have Hi := norm_original_cut_metric_inverse_uniform h close
  have Hr (i j:Ix3) : |(h⁻¹) i j-(if i=j then 1 else 0)|≤6*A*W :=
    (norm_original_inverse_near_identity_price h invx 2 (A*W) (by norm_num) Ha Hi i j).trans_eq (by ring)
  refine ⟨?_,?_⟩
  · intro w
    have Jsum (z:E) : J z=∑i:Ix3,z i • J (endUnitAxis i) := calc
      J z=J (∑i:Ix3,z i • endUnitAxis i) := congrArg (fun w:E=>J w) (sum_smul_endUnitAxis z).symm
      _=∑i:Ix3,J (z i • endUnitAxis i) := map_sum J _ _
      _=_ := Finset.sum_congr rfl (fun i _=>J.map_smul (z i) (endUnitAxis i))
    calc
      _=∑i:Ix3,w i*(show ℝ from Q.raw.g p (J (endUnitAxis i)) (J y)) := by
        conv_lhs => rw [Jsum w]
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
      _=∑i:Ix3,w i*(∑k:Ix3,h i k*y k) := by
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg (fun a:ℝ=>w i*a)
        rw [Jsum y,map_sum]
        simp only [map_smul,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [eq,mul_comm]
      _=_ := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun z=>w i*z) (congrFun exactY i)
  · have C (i:Ix3) : |y i-v i|≤18*A*‖v‖*W := by
      have H : y i-v i=∑j:Ix3,((h⁻¹) i j-(if i=j then 1 else 0))*v j := by
        let δ:=fun j:Ix3=>if i=j then (1:ℝ) else 0
        have I : (∑ j:Ix3,δ j*v j)=v i := by simp [δ]
        change (∑j:Ix3,(h⁻¹) i j*v j)-v i=_
        rw [←I,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have vv (j:Ix3) : |v j|≤‖v‖ := by
        exact (PiLp.norm_apply_le v j : ‖v j‖≤‖v‖)
      rw [H]
      calc
        _≤_ := Finset.abs_sum_le_sum_abs _ _
        _≤∑_j:Ix3,6*A*W*‖v‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (Hr i j) (vv j) (abs_nonneg _) (by positivity)
        _=_ := by simp;ring
    calc
      _=‖∑i:Ix3,(y i-v i) • endUnitAxis i‖ := congrArg norm (sum_smul_endUnitAxis (y-v)).symm
      _≤∑i:Ix3,‖(y i-v i) • endUnitAxis i‖ := norm_sum_le _ _
      _≤∑_i:Ix3,18*A*‖v‖*W := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,norm_original_end_axis_unit,mul_one]
        exact C i
      _=(54*A*‖v‖)*W := by simp;ring
      _≤(1+54*A*‖v‖)*W := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_original_fixed_covector_raise_reads_all_physical_legs
