import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2
import TOD2_NORM_ORIGINAL_KID_COMPONENTS_C2
import TOD2_NORM_ORIGINAL_STATIONARY_FLOWBOX_TENSORS_R3
import TOD2_NORM_ACTUAL_NULL_LAPSE_ALIGNED_O2_R4

/-! The shift used by the graph is the genuine g(T, dι·)
after one fixed time rescaling and one orthogonal change of
spatial Cartesian coordinates. Both derivative orders and
the limit dz accompany exactly that same coefficient. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2500000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normActualNormalizedNullShift (a : ℝ) (Q : E→L[ℝ]E) (x : E) (i : Ix3) : ℝ :=
  a⁻¹*∑j:Ix3,Q (endUnitAxis i) j*H.normOriginalGlobalKillingRows (Q x) j.succ

theorem norm_actual_null_shift_reads_real_flow_slice (a : ℝ) (Q : E→L[ℝ]E)
    (x : E) (i : Ix3) :
    H.normActualNormalizedNullShift a Q x i=
      H.normRealFlowCutTensor H.g (Q x) (a⁻¹,0) (0,Q (endUnitAxis i)) := by
  let y := Q x
  let v := Q (endUnitAxis i)
  let A := mfderiv CutModel STModel H.selectedEnd.ι y
  let G := H.g (H.selectedEnd.ι y) (H.T (H.selectedEnd.ι y))
  have real : H.normRealFlowCutTensor H.g y (a⁻¹,0) (0,v)=a⁻¹*G (A v) := by
    change H.g (H.selectedEnd.ι y) (a⁻¹ • H.T (H.selectedEnd.ι y)+A 0)
      ((0:ℝ) • H.T (H.selectedEnd.ι y)+A v)=a⁻¹*G (A v)
    rw [map_zero,zero_smul,add_zero,zero_add,map_smul]
    rfl
  rw [real]
  apply congrArg (fun b:ℝ=>a⁻¹*b)
  change (∑j:Ix3,v j*G (A (endUnitAxis j)))=G (A v)
  let B : E →L[ℝ] ℝ := G.comp A
  exact (calc
    G (A v)=G (A (∑j:Ix3,v j • endUnitAxis j)) :=
      congrArg (fun u:E=>G (A u)) (norm_actual_cartesian_axis_expansion v)
    _=∑j:Ix3,B (v j • endUnitAxis j) := map_sum B _ _
    _=_ := by
      apply Finset.sum_congr rfl
      intro j _
      change B (v j • endUnitAxis j)=v j*B (endUnitAxis j)
      exact (map_smul B (v j) (endUnitAxis j))).symm

theorem norm_actual_normalized_null_shift_O2
    (p : Ix4→ℝ) (a R A δ : ℝ) (a0 : 0<a) (A0 : 0<A) (hδ : δ≤H.selectedEnd.exponent)
    (Q : E→L[ℝ]E) (preserves : ∀u v:E,inner ℝ (Q u) (Q v)=inner ℝ u v)
    (align : ∀u,inner ℝ (WithLp.toLp 2 (fun i:Ix3=>p i.succ)) (Q u)=
      a*inner ℝ (endUnitAxis (2:Ix3)) u)
    (rates : ∀x:E,R<‖x‖→
      (∀i:Ix4,|H.normOriginalGlobalKillingRows x i-p i|≤A*‖x‖^(-H.selectedEnd.exponent:ℝ)) ∧
      (∀i:Ix4,∀j:Ix3,|D (fun y=>H.normOriginalGlobalKillingRows y i) (endUnitAxis j) x|≤
        A*‖x‖^(-1-H.selectedEnd.exponent:ℝ)) ∧
      ∀i:Ix4,∀j k:Ix3,|D (D (fun y=>H.normOriginalGlobalKillingRows y i) (endUnitAxis j))
        (endUnitAxis k) x|≤A*‖x‖^(-2-H.selectedEnd.exponent:ℝ)) :
    ∃R'≥max H.R 1,∃C>0,∀x:E,R'<‖x‖→∀i:Ix3,
      NormWeightedCartesianJet (fun y=>H.normActualNormalizedNullShift a Q y i)
        (if i=2 then 1 else 0) x
        (C*‖x‖^(-δ:ℝ)) (C*‖x‖^(-1-δ:ℝ)) (C*‖x‖^(-2-δ:ℝ)) := by
  obtain ⟨S,s,Smooth⟩ := H.norm_original_Killing_rows_are_C2
  let q := norm_original_general_null_rotation_preserves_norm Q preserves
  let C := a⁻¹*(27*A)
  have c0 : 0<C := by positivity
  refine ⟨max R S,s.trans (le_max_right _ _),C,c0,fun x hx i=>?_⟩
  have rr : R<‖Q x‖ := by rw [q];exact (le_max_left _ _).trans_lt hx
  have rs : S<‖Q x‖ := by rw [q];exact (le_max_right _ _).trans_lt hx
  have one : 1≤‖x‖ := ((le_max_right H.R 1).trans s).trans ((le_max_right _ _).trans hx.le)
  let α := H.selectedEnd.exponent
  let w := Q (endUnitAxis i)
  let f := fun j:Ix3=>fun y:E=>H.normOriginalGlobalKillingRows y j.succ
  have mu (j : Ix3) : |w j|≤1 :=
    (norm_actual_spatial_coordinate_abs_le w j).trans_eq ((q _).trans (norm_original_end_axis_unit i))
  let W := fun k:ℝ=>‖x‖^(-k-α:ℝ)
  have wP (n : ℝ) : W n≤‖x‖^(-n-δ:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one (by linarith only [hδ])
  have baseJet (j : Ix3) : NormWeightedCartesianJet (f j) (p j.succ) (Q x)
      (A*W 0) (A*W 1) (A*W 2) := by
    obtain ⟨z,d,e⟩ := rates (Q x) rr
    rw [q] at z d e
    exact ⟨Smooth (Q x) rs j.succ,by simpa only [W,neg_zero,zero_sub] using z j.succ,d j.succ,e j.succ⟩
  have jet (j : Ix3) := norm_weighted_cartesianJet_fixed_rotate Q q (f j) (p j.succ) x
    (A*W 0) (A*W 1) (A*W 2) (baseJet j)
  have scale (j : Ix3) := norm_weighted_cartesianJet_scale (w j) (p j.succ)
    (fun y=>f j (Q y)) x (A*W 0) (3*(A*W 1)) (9*(A*W 2)) (jet j)
  have U (n : ℝ) : 0≤W n := Real.rpow_nonneg (norm_nonneg _) _
  have S₀ (j : Ix3) : NormWeightedCartesianJet (fun y=>w j*f j (Q y)) (w j*p j.succ) x
      (A*W 0) (3*(A*W 1)) (9*(A*W 2)) :=
    norm_weighted_cartesianJet_mono _ _ _ _ _ _ _ _ _ (scale j)
      ((mul_le_mul_of_nonneg_right (mu j) (mul_nonneg A0.le (U 0))).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right (mu j) (mul_nonneg (by norm_num) (mul_nonneg A0.le (U 1)))).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right (mu j) (mul_nonneg (by norm_num) (mul_nonneg A0.le (U 2)))).trans_eq (one_mul _))
  have G := norm_weighted_cartesianJet_sum Finset.univ
    (fun j y=>w j*f j (Q y)) (fun j=>w j*p j.succ) x
    (fun _=>A*W 0) (fun _=>3*(A*W 1)) (fun _=>9*(A*W 2)) (fun j _=>S₀ j)
  have G₀ : NormWeightedCartesianJet (fun y=>∑j:Ix3,w j*f j (Q y))
      (∑j:Ix3,w j*p j.succ) x (3*(A*W 0)) (3*(3*(A*W 1))) (3*(9*(A*W 2))) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using G
  have last := norm_weighted_cartesianJet_scale a⁻¹ (∑j:Ix3,w j*p j.succ)
    (fun y=>∑j:Ix3,w j*f j (Q y)) x _ _ _ G₀
  have aCoord : inner ℝ (endUnitAxis (2:Ix3)) (endUnitAxis i)=(if i=2 then 1 else 0) := by
    rw [PiLp.inner_apply]
    have u (j : Ix3) (k : Ix3) : endUnitAxis j k=(if j=k then 1 else (0:ℝ)) := rfl
    simp [u,mul_ite,eq_comm]
  have shiftLim : a⁻¹*(∑j:Ix3,w j*p j.succ)=(if i=2 then 1 else 0) := by
    have jj := align (endUnitAxis i)
    rw [aCoord,PiLp.inner_apply] at jj
    have ee : ∑j:Ix3,w j*p j.succ=∑j:Ix3,inner ℝ
        (((WithLp.toLp 2 (fun b:Ix3=>p b.succ)):E) j) (w j) := by
      apply Finset.sum_congr rfl
      intro j _
      rfl
    rw [ee,jj,←mul_assoc,inv_mul_cancel₀ a0.ne',one_mul]
  rw [shiftLim,abs_of_pos (inv_pos.mpr a0)] at last
  have reserve (n : ℝ) (m : ℝ) (hm : 0≤m) (hle : m≤27) :
      a⁻¹*(m*(A*W n))≤C*‖x‖^(-n-δ:ℝ) := by
    have h := mul_le_mul hle (wP n) (U n) (by norm_num : (0:ℝ)≤27)
    have j := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_pos.mpr a0).le A0.le)
    unfold C
    calc
      _=(a⁻¹*A)*(m*W n) := by ring
      _≤_ := by
        calc
          _≤(a⁻¹*A)*(27*‖x‖^(-n-δ:ℝ)) := j
          _=_ := by ring
  have z₀ : a⁻¹*(3*(A*W 0))≤C*‖x‖^(-δ:ℝ) := by
    simpa only [neg_zero,zero_sub] using reserve 0 3 (by norm_num) (by norm_num)
  have z₁ : a⁻¹*(3*(3*(A*W 1)))≤C*‖x‖^(-1-δ:ℝ) := by
    convert reserve 1 9 (by norm_num) (by norm_num) using 1; ring
  have z₂ : a⁻¹*(3*(9*(A*W 2)))≤C*‖x‖^(-2-δ:ℝ) := by
    convert reserve 2 27 (by norm_num) le_rfl using 1; ring
  exact norm_weighted_cartesianJet_mono _ _ _ _ _ _ _ _ _ last z₀ z₁ z₂

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_null_shift_reads_real_flow_slice
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_null_shift_O2

