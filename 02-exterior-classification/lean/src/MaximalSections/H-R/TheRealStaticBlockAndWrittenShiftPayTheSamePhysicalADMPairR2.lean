import C30RLead14SameTemporalFillingSeed
import C30RLead14NativeFiniteOldPriceR2
import TOD4_MAXIMAL_FILLING_SHIFT_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

def c30rTod5OriginalPhysicalSpatialLift : SpaceModel→L[ℝ]SpaceTimeModel :=
  actualAxisRepack.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)

def c30rTod5OriginalStaticSpatialMetric (H : Matrix Ix4 Ix4 ℝ) :
    SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ :=
  (chartB (fun _=>H) 0).bilinearComp c30rTod5OriginalPhysicalSpatialLift c30rTod5OriginalPhysicalSpatialLift

private theorem c30rTod5_written_time_column_is_the_true_repack_axis :
    actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0 := by
  ext i
  obtain ⟨a,b⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),(0:SpaceModel))
  cases i using Fin.cases with
  | zero => rw [a]; rfl
  | succ i => rw [b]; rfl

/-- A zero mixed inverse time column in the same original Lorentz
matrix forces the original covariant off-slot vanishing and a
strictly negative time entry. There is no separately prescribed
lapse or spatial block. -/
theorem c30rTod5_the_same_static_inverse_column_pays_its_covariant_time_and_zero_cross_slots
    (H : Matrix Ix4 Ix4 ℝ) (D : IsUnit H.det) (S : H.transpose=H)
    (T : (H⁻¹) 0 0<0) (P : ∀ i : Ix3,(H⁻¹) i.succ 0=0) :
    H 0 0<0 ∧ (∀ i : Ix3,H i.succ 0=0) ∧ ∀ i : Ix3,H 0 i.succ=0 := by
  have E (i : Ix4) : H i 0*(H⁻¹ 0 0)=(1:Matrix Ix4 Ix4 ℝ) i 0 := by
    have H₁ : (H*H⁻¹) i 0=(1:Matrix Ix4 Ix4 ℝ) i 0 := by rw [Matrix.mul_nonsing_inv H D]
    change (∑ j : Ix4,H i j*(H⁻¹ j 0))=(1:Matrix Ix4 Ix4 ℝ) i 0 at H₁
    rw [Fin.sum_univ_succ] at H₁
    simpa only [P,mul_zero,Finset.sum_const_zero,add_zero] using H₁
  have h0 : H 0 0<0 := by
    have e : H 0 0*(H⁻¹ 0 0)=1 := by simpa [Matrix.one_apply] using E 0
    by_contra! z
    have r := mul_nonpos_of_nonneg_of_nonpos z T.le
    linarith only [e,r]
  have cross (i : Ix3) : H i.succ 0=0 := by
    have r : H i.succ 0*(H⁻¹ 0 0)=0 := by simpa only [Matrix.one_apply,Fin.succ_ne_zero,if_false] using E i.succ
    exact (mul_eq_zero.mp r).resolve_right T.ne
  exact ⟨h0,cross,fun i=>(congrArg (fun K : Matrix Ix4 Ix4 ℝ=>K i.succ 0) S).trans (cross i)⟩

private theorem c30rTod5_actual_ADM_shear_acts_by_the_same_physical_angular_shift
    (z : SpaceModel) (s : ℝ) (U : ℝ×SpaceModel) :
    (actualFillingADMShear (fun i=>z i) s) *ᵥ (fun i=>(actualAxisRepack.symm U) i)=
      fun i=>actualAxisRepack.symm (U.1,U.2+(s*U.1) • z) i := by
  let a : Ix4→ℝ := fun i=>actualAxisRepack.symm U i
  let b : Ix4→ℝ := fun i=>s*actualFillingADMSpatialShift (fun i=>z i) i
  let d := actualFillingADMTimeCovector
  have P : ∀ i,(rankTerm b d *ᵥ a) i=b i*U.1 := by
    intro i
    change (∑ j : Ix4,rankTerm b d i j*a j)=_
    rw [Fin.sum_univ_succ]
    obtain ⟨A,_⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots U
    simp only [a,A,rankTerm_slot,d,actualFillingADMTimeCovector,Fin.cases_zero,Fin.cases_succ,
      one_mul,mul_one,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  have E : actualFillingADMShear (fun i=>z i) s=1+rankTerm b d := by
    simp only [actualFillingADMShear,actualRankA,b,d,div_one]
  rw [E,Matrix.add_mulVec,Matrix.one_mulVec]
  funext i
  obtain ⟨A,B⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots U
  obtain ⟨C,D⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots (U.1,U.2+(s*U.1) • z)
  change a i+(rankTerm b d *ᵥ a) i=_
  rw [P i]
  cases i using Fin.cases with
  | zero =>
    change (actualAxisRepack.symm U) 0+b 0*U.1=_
    have bv : b 0=0 := by
      change s*0=0
      exact mul_zero s
    rw [A,bv,zero_mul,add_zero,C]
  | succ i =>
    change (actualAxisRepack.symm U) i.succ+b i.succ*U.1=_
    have bv : b i.succ=s*z i := rfl
    rw [B,bv,D]
    change U.2 i+(s*z i)*U.1=U.2 i+(s*U.1)*z i
    ring

/-- The native chart matrices of the actual filled shift homotopy
are exactly its lapse–spatial metric–shift expression used by the
filled path length argument. Every constituent is read from the
same static matrix or its actual original shift column. -/
theorem c30rTod5_the_original_native_static_block_and_same_shift_read_the_real_ADM_split_on_every_pair
    (H : Matrix Ix4 Ix4 ℝ) (D : IsUnit H.det) (S : H.transpose=H)
    (T : (H⁻¹) 0 0<0) (P : ∀ i : Ix3,(H⁻¹) i.succ 0=0)
    (z : SpaceModel) (s : ℝ) (U W : ℝ×SpaceModel) :
    let A := Real.sqrt (-H 0 0)
    let h := c30rTod5OriginalStaticSpatialMetric H
    let G := actualFillingADMShiftMatrix H (fun i=>z i) s
    0<A ∧ chartB (fun _=>G) 0 (actualAxisRepack.symm U) (actualAxisRepack.symm W)=
      filledADMShiftPair A h z s U W := by
  intro A h G
  obtain ⟨H0,cross,rev⟩ := c30rTod5_the_same_static_inverse_column_pays_its_covariant_time_and_zero_cross_slots H D S T P
  have A0 : 0<A := Real.sqrt_pos.mpr (neg_pos.mpr H0)
  have A2 : A^2= -H 0 0 := Real.sq_sqrt (neg_nonneg.mpr H0.le)
  refine ⟨A0,?_⟩
  let Q := actualFillingADMShear (fun i=>z i) s
  let U' : ℝ×SpaceModel := (U.1,U.2+(s*U.1) • z)
  let W' : ℝ×SpaceModel := (W.1,W.2+(s*W.1) • z)
  have GQ : G=Q.transpose*H*Q := by
    change 1 • (Q.transpose*H*Q)=Q.transpose*H*Q
    exact one_smul _ _
  have dot (H : Matrix Ix4 Ix4 ℝ) (a b : SpaceTimeModel) :
      chartB (fun _=>H) 0 a b=(fun i=>a i) ⬝ᵥ (H *ᵥ (fun i=>b i)) := by
    rw [chartB_eval,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j : Ix4,H i j*(a i*b j))=a i*(∑ j : Ix4,H i j*b j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have tr : chartB (fun _=>G) 0 (actualAxisRepack.symm U) (actualAxisRepack.symm W)=
      chartB (fun _=>H) 0 (actualAxisRepack.symm U') (actualAxisRepack.symm W') := by
    rw [dot,dot,GQ,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
    let α : Ix4→ℝ := fun i=>(actualAxisRepack.symm U) i
    let β : Ix4→ℝ := fun i=>(actualAxisRepack.symm W) i
    change α ⬝ᵥ (Q.transpose *ᵥ (H *ᵥ (Q *ᵥ β))) = _
    have move : (Q *ᵥ α) ⬝ᵥ (H *ᵥ (Q *ᵥ β)) =
        α ⬝ᵥ (Q.transpose *ᵥ (H *ᵥ (Q *ᵥ β))) := by
      simpa only [Matrix.transpose_transpose] using
        actualFilling_dot_pair_transpose_vector Q.transpose α (H *ᵥ (Q *ᵥ β))
    have u : Q *ᵥ α = fun i=>(actualAxisRepack.symm U') i :=
      c30rTod5_actual_ADM_shear_acts_by_the_same_physical_angular_shift z s U
    have w : Q *ᵥ β = fun i=>(actualAxisRepack.symm W') i :=
      c30rTod5_actual_ADM_shear_acts_by_the_same_physical_angular_shift z s W
    rw [←move,u,w]
  rw [tr]
  have read (q : ℝ×SpaceModel) :
      actualAxisRepack.symm q=q.1 • eAxis 0+c30rTod5OriginalPhysicalSpatialLift q.2 := by
    have E : q=q.1 • ((1:ℝ),(0:SpaceModel))+(0,q.2) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [E]
    rw [map_add,map_smul,c30rTod5_written_time_column_is_the_true_repack_axis]
    rfl
  let g := chartB (fun _=>H) 0
  have time : g (eAxis 0) (eAxis 0)=H 0 0 := by
    change chartB (fun _=>H) 0 (eAxis 0) (eAxis 0)=_
    simp [chartB_eval,eAxis,Fin.sum_univ_succ]
  have zero (v : SpaceModel) : g (eAxis 0) (c30rTod5OriginalPhysicalSpatialLift v)=0 ∧
      g (c30rTod5OriginalPhysicalSpatialLift v) (eAxis 0)=0 := by
    have x₀ : c30rTod5OriginalPhysicalSpatialLift v 0=0 :=
      (c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),v)).1
    change chartB (fun _=>H) 0 (eAxis 0) (c30rTod5OriginalPhysicalSpatialLift v)=0∧
      chartB (fun _=>H) 0 (c30rTod5OriginalPhysicalSpatialLift v) (eAxis 0)=0
    have h01 : H 0 1=0 := rev 0
    have h02 : H 0 2=0 := rev 1
    have h03 : H 0 3=0 := rev 2
    have h10 : H 1 0=0 := cross 0
    have h20 : H 2 0=0 := cross 1
    have h30 : H 3 0=0 := cross 2
    constructor <;>
      simp [chartB_eval,eAxis,Fin.sum_univ_succ,x₀,h01,h02,h03,h10,h20,h30]
  change g (actualAxisRepack.symm U') (actualAxisRepack.symm W')=
    -(A^2*U.1*W.1)+h U'.2 W'.2
  rw [read,read]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    time,(zero W'.2).1,(zero U'.2).2,mul_zero,zero_mul,add_zero,zero_add,A2,neg_mul,neg_neg]
  change W'.1*(U'.1*H 0 0)+h U'.2 W'.2=H 0 0*U.1*W.1+h U'.2 W'.2
  dsimp only [U',W']
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_static_inverse_column_pays_its_covariant_time_and_zero_cross_slots
#print axioms EMClassification.Tod4.c30rTod5_the_original_native_static_block_and_same_shift_read_the_real_ADM_split_on_every_pair
