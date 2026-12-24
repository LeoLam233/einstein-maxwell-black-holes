import integration_tod3.StationaryActualBoxCorrectedClosure
import TOD4_ACTUAL_AF_MAXWELL_FULL_NORMALIZATION
import TOD4_ACTUAL_AF_MAXWELL_FROM_ORIGINAL_INPUT
import TOD2_NORM_ORIGINAL_KILLING_ROWS_UNIFORM_R2

/-! End normalization of the true corrected twist. The Maxwell
terms multiply their actual normalized potentials and contracted
physical AF decay, so they retain the full original exponent. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_twistTail_contraction_same_sum (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) (x : SpaceModel) :
    let F := H.F
    let G := actualOrientedDual o H.g F
    let L := actualOrientedDual o H.g (actualOriginalKillingTensor H)
    let y := H.selectedEnd.ι x
    originalTailMaxwellContraction H (actualCorrectedTwistTwo H o a b) x=
      originalTailMaxwellContraction H L x-
      (2:ℝ) • (a y • originalTailMaxwellContraction H G x-b y • originalTailMaxwellContraction H F x) := by
  apply ContinuousLinearMap.ext
  intro u
  let y := H.selectedEnd.ι x
  let t := H.T y
  let v := mfderiv CutModel STModel H.selectedEnd.ι x u
  let L := actualOrientedDual o H.g (actualOriginalKillingTensor H) y t
  let F := H.F y t
  let G := actualOrientedDual o H.g H.F y t
  change (L-(2:ℝ) • (a y • G-b y • F)) v=L v-(2:ℝ) • (a y • G v-b y • F v)
  simp only [sub_apply,smul_apply]

theorem actual_twistTail_contraction_price (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) (x : SpaceModel)
    (hx : 0<‖x‖) (C M₀ A α : ℝ) (Mpos : 0≤M₀)
    (ka : ‖originalTailMaxwellContraction H (actualOrientedDual o H.g (actualOriginalKillingTensor H)) x‖≤
      A*‖x‖^(-1-α:ℝ))
    (hf : ‖originalTailMaxwellContraction H H.F x‖≤C*‖x‖^(-1-α/2:ℝ))
    (hg : ‖originalTailMaxwellContraction H (actualOrientedDual o H.g H.F) x‖≤
      C*‖x‖^(-1-α/2:ℝ))
    (ha : ‖a (H.selectedEnd.ι x)‖≤M₀*‖x‖^(-α/2:ℝ))
    (hb : ‖b (H.selectedEnd.ι x)‖≤M₀*‖x‖^(-α/2:ℝ)) :
    ‖originalTailMaxwellContraction H (actualCorrectedTwistTwo H o a b) x‖≤
      (A+4*M₀*C)*‖x‖^(-1-α:ℝ) := by
  let y := H.selectedEnd.ι x
  let L := originalTailMaxwellContraction H (actualOrientedDual o H.g (actualOriginalKillingTensor H)) x
  let F := originalTailMaxwellContraction H H.F x
  let G := originalTailMaxwellContraction H (actualOrientedDual o H.g H.F) x
  have wt : (‖x‖^(-α/2:ℝ))*(‖x‖^(-1-α/2:ℝ))=‖x‖^(-1-α:ℝ) := by
    rw [←Real.rpow_add hx]
    congr 1
    ring
  have ca : ‖a y • G‖≤M₀*C*‖x‖^(-1-α:ℝ) := by
    rw [norm_smul]
    calc
      _ ≤ (M₀*‖x‖^(-α/2:ℝ))*(C*‖x‖^(-1-α/2:ℝ)) :=
        mul_le_mul ha hg (norm_nonneg _) (mul_nonneg Mpos (Real.rpow_nonneg hx.le _))
      _ = _ := by rw [←wt]; ring
  have cb : ‖b y • F‖≤M₀*C*‖x‖^(-1-α:ℝ) := by
    rw [norm_smul]
    calc
      _ ≤ (M₀*‖x‖^(-α/2:ℝ))*(C*‖x‖^(-1-α/2:ℝ)) :=
        mul_le_mul hb hf (norm_nonneg _) (mul_nonneg Mpos (Real.rpow_nonneg hx.le _))
      _ = _ := by rw [←wt]; ring
  have C2 : ‖(2:ℝ) • (a y • G-b y • F)‖≤
      2*(M₀*C*‖x‖^(-1-α:ℝ)+M₀*C*‖x‖^(-1-α:ℝ)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ca cb)) (by norm_num)
  rw [actual_twistTail_contraction_same_sum H o a b x]
  change ‖L-(2:ℝ) • (a y • G-b y • F)‖≤_
  calc
    _ ≤ ‖L‖+‖(2:ℝ) • (a y • G-b y • F)‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add ka C2).trans_eq (by ring)

theorem actual_corrected_twistTail_contraction_continuous
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (actualOrientedDual o H.g H.F x (H.T x))) :
    ContinuousOn (originalTailMaxwellContraction H (actualCorrectedTwistTwo H o a b))
      {x : SpaceModel | H.R<‖x‖} := by
  refine actualOriginalTailContraction_continuous H (actualCorrectedTwistTwo H o a b) ?_
  intro p z hz hd
  have qa := ha _ hd
  have qb := hb _ hd
  have sj := (actual_oldCorrected_pair_production H o a b p z hz hd qa qb).2.1
  have eq : coordTensor (actualCorrectedTwistTwo H o a b) p=actualOldCorrectedIm H o a b p :=
    funext (fun x=>(actualOldCorrectedIm_is_physical H o a b p x).symm)
  rw [eq]
  exact sj

set_option maxHeartbeats 850000 in
theorem actual_twist_normalizes_from_same_Killing_price
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (actualOrientedDual o H.g H.F x (H.T x)))
    (R₀ M₀ : ℝ) (Mp : 0≤M₀)
    (af : ∀ x : SpaceModel,R₀<‖x‖ →
      ‖a (H.selectedEnd.ι x)‖≤M₀*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
      ‖b (H.selectedEnd.ι x)‖≤M₀*‖x‖^(-H.selectedEnd.exponent/2:ℝ))
    (RK CK : ℝ) (CK0 : 0≤CK)
    (K : ∀ x : SpaceModel,RK<‖x‖ →
      ‖originalTailMaxwellContraction H (actualOrientedDual o H.g (actualOriginalKillingTensor H)) x‖
        ≤CK*‖x‖^(-1-H.selectedEnd.exponent:ℝ)) :
    ∃ R>0,∃ C>0,∃ ψ : M→ℝ,
      (∀ x∈H.outside,HasMFDerivAt STModel RModel ψ x (actualCorrectedTwistTwo H o a b x (H.T x))) ∧
      (∀ x∈H.outside,∀ t,ψ (H.flow.eval t x)=ψ x) ∧
      ∀ x : SpaceModel,max (2*R) (R+1)<‖x‖ →
        ‖ψ (H.selectedEnd.ι x)‖≤originalPotentialPrice C H.selectedEnd.exponent*‖x‖^(-H.selectedEnd.exponent:ℝ) := by
  obtain ⟨RT,_,CT,hCT,hT⟩ := H.norm_original_Killing_component_uniform_bound
  obtain ⟨RF,rF,CF,cF,FG⟩ := actualOriginalBothTailContractions_decay H o RT CT hCT hT
  obtain ⟨ψ,dh,sh⟩ := actualGlobalErnstTwistPrimitive H o a b ha hb
  let R := max RF (max R₀ RK)
  let C := CK+4*M₀*CF+1
  have RH : H.R≤R := ((le_max_left H.R 1).trans rF).trans (le_max_left _ _)
  have R1 : 1≤R := ((le_max_right H.R 1).trans rF).trans (le_max_left _ _)
  have Rp : 0<R := zero_lt_one.trans_le R1
  have Cp : 0<C := by dsimp [C]; positivity
  have pow (x : SpaceModel) (hx : R<‖x‖) :
      ‖originalTailMaxwellContraction H (actualCorrectedTwistTwo H o a b) x‖≤C*‖x‖^(-1-H.selectedEnd.exponent:ℝ) := by
    have h0 := ((le_max_left R₀ RK).trans (le_max_right RF _)).trans_lt hx
    have hk := ((le_max_right R₀ RK).trans (le_max_right RF _)).trans_lt hx
    have hf := (le_max_left RF (max R₀ RK)).trans_lt hx
    have BB := actual_twistTail_contraction_price H o a b x (Rp.trans hx) CF M₀ CK H.selectedEnd.exponent
      Mp (K x hk) (FG x hf).1 (FG x hf).2 (af x h0).1 (af x h0).2
    exact BB.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (norm_nonneg _) _))
  have cont := (actual_corrected_twistTail_contraction_continuous H o a b ha hb).mono
    (fun _ hx=>RH.trans_lt hx)
  obtain ⟨ψ',dψ,sψ,pψ⟩ := actualOriginalTailPrimitive_normalize H (actualCorrectedTwistTwo H o a b) ψ dh sh
    R H.selectedEnd.exponent C Rp RH H.selectedEnd.af.1 Cp.le cont pow
  exact ⟨R,Rp,C,Cp,ψ',dψ,sψ,pψ⟩

#print axioms actual_twistTail_contraction_price
#print axioms actual_corrected_twistTail_contraction_continuous
#print axioms actual_twist_normalizes_from_same_Killing_price
end
end EMClassification.Tod3.ChartCovariance

