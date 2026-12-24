import TOD6_HORIZON_ACTUAL_AC_AUX_CLOCK_INVERSE_JET_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter Function MeasureTheory
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

/-- A local affine arclength primitive on the original physical curve
has the same increments as the global rough arclength clock. Only the
same a.e. derivative is needed; no smooth inverse of the rough clock
is presumed. -/
theorem actualS1_same_ae_length_density_pays_local_affine_clock_increment
    (ρ L : ℝ→ℝ) (a b : ℝ) (K : NNReal)
    (Lip : LipschitzOnWith K L (Ioo a b))
    (jet : ∀ᵐ u ∂(volume : Measure ℝ),u∈Ioo a b→HasDerivAt L (ρ u) u)
    (x y : ℝ) (X : x∈Ioo a b) (Y : y∈Ioo a b) (xy : x≤y) :
    L y-L x=∫ u in x..y,ρ u := by
  have subset : uIcc x y⊆Ioo a b := by
    rw [uIcc_of_le xy]
    exact fun _ z=>⟨X.1.trans_le z.1,z.2.trans_lt Y.2⟩
  have AC : AbsolutelyContinuousOnInterval L x y :=
    (Lip.mono subset).absolutelyContinuousOnInterval
  rw [←AC.integral_deriv_eq_sub,intervalIntegral.integral_of_le xy,
    intervalIntegral.integral_of_le xy]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae jet,ae_restrict_mem measurableSet_Ioc] with t J T
  exact (J ⟨X.1.trans T.1,T.2.trans_lt Y.2⟩).deriv

/-- An old physical arc was read as I after τ in its genuine affine chart.
After one global auxiliary-length change of clock the same local arc is
read through the smooth inverse of the same auxiliary affine primitive.
This isolates the exact local speed change. -/
theorem actualS1_same_rough_curve_after_global_length_reads_local_affine_inverse
    (ρ F ψ Len τ : ℝ→ℝ) (I : ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel)
    (lo hi t : ℝ) (T : t∈Ioo lo hi) (K : NNReal)
    (psi : Continuous ψ) (inverseR : ∀ s,F (ψ s)=s) (inverseL : ∀ s,ψ (F s)=s)
    (diff : ∀ x y,x≤y→F y-F x=∫ v in x..y,ρ v)
    (Lip : LipschitzOnWith K (Len∘τ) (Ioo lo hi))
    (jet : ∀ᵐ u ∂(volume : Measure ℝ),u∈Ioo lo hi→HasDerivAt (Len∘τ) (ρ u) u)
    (read : ∀ᶠ s in 𝓝 t,b s=I (τ s))
    (D : ℝ→ℝ) (m : ℝ) (m0 : 0<m)
    (hDer : ∀ s,HasDerivAt Len (D s) s) (hD : ∀ s,m≤D s) :
    ∃ ψloc : ℝ→ℝ,Continuous ψloc ∧
      (∀ s,HasDerivAt ψloc (D (ψloc s))⁻¹ s) ∧
      ψloc (Len (τ t))=τ t ∧
      ∀ᶠ s in 𝓝 (F t),
        τ (ψ s)=ψloc (Len (τ t)+(s-F t)) ∧
        b (ψ s)=I (ψloc (Len (τ t)+(s-F t))) := by
  obtain ⟨q,qC,_,qL,qJ⟩ := horizon_uniform_positive_clock_inverse Len D m m0 hDer hD
  refine ⟨q,qC,qJ,qL (τ t),?_⟩
  have E : ∀ᶠ s in 𝓝 t,s∈Ioo lo hi ∧ b s=I (τ s) :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo lo hi from Ioo_mem_nhds T.1 T.2).and read
  have J : ∀ᶠ s in 𝓝 (F t),ψ s∈Ioo lo hi ∧ b (ψ s)=I (τ (ψ s)) := by
    have cont := (psi.continuousAt (x:=F t)).tendsto
    rw [inverseL] at cont
    exact cont.eventually E
  filter_upwards [J] with s S
  have eq : Len (τ (ψ s))=Len (τ t)+(s-F t) := by
    rcases le_total t (ψ s) with E|E
    · have P := actualS1_same_ae_length_density_pays_local_affine_clock_increment ρ (Len∘τ)
        lo hi K Lip jet t (ψ s) T S.1 E
      rw [←diff t (ψ s) E,inverseR] at P
      change Len (τ (ψ s))-Len (τ t)=s-F t at P
      linarith only [P]
    · have P := actualS1_same_ae_length_density_pays_local_affine_clock_increment ρ (Len∘τ)
        lo hi K Lip jet (ψ s) t S.1 T E
      rw [←diff (ψ s) t E,inverseR] at P
      change Len (τ t)-Len (τ (ψ s))=F t-s at P
      linarith only [P]
  have Q := (qL (τ (ψ s))).symm.trans (congrArg q eq)
  exact ⟨Q,S.2.trans (congrArg I Q)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_ae_length_density_pays_local_affine_clock_increment
#print axioms EMClassification.Tod4.actualS1_same_rough_curve_after_global_length_reads_local_affine_inverse
