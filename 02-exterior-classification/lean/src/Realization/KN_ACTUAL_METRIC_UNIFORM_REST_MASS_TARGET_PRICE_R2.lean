
import TOD2_REALIZATION_KN_ACTUAL_SAME_COMPACT_CARTESIAN_REST_MASS_JETS_R5

/-! The exact same compact Cartesian coefficients give the source
epsilon/r rest mass read and the original unchanged time norm. -/
namespace EMClassification.KNConverse
open Set Filter Function ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
local notation "E" => SpaceTimeModel

theorem kn_actual_same_compact_cartesian_one_uniform_zeroth_mass_remainder (P:Parameters) :
    ∃R≥1,∃ C>0,∀z:E,R<‖spatialOf z‖→∀i j:Ix4,
      |knActualCompactWrittenMetric P z i j-decayMonopole P.M z i j|≤C/‖spatialOf z‖^2 := by
  obtain ⟨R,R1,H⟩:=kn_actual_same_shifted_cartesian_metric_has_uniform_weight_two_remainder P
  choose c c0 A using (fun i j:Ix4=>H 0 i j)
  let C:=1+∑i:Ix4,∑j:Ix4,c i j
  have C₀:0<C:=add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>(c0 i j).le)))
  have B (i j:Ix4):c i j≤C:=
    (Finset.single_le_sum (fun a (_:a∈Finset.univ)=>(c0 i a).le) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f:=fun a:Ix4=>∑b:Ix4,c a b)
        (fun a _=>Finset.sum_nonneg (fun b _=>(c0 a b).le)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_one))
  refine ⟨R,R1,C,C₀,fun z Z i j=>?_⟩
  let f:=knActualRestMassResidualInSameCartesian P i j
  have D := A i j (spatialOf z) Z
  rw [norm_iteratedFDeriv_zero] at D
  change ‖f (spatialOf z)‖≤c i j/‖spatialOf z‖^(0+2) at D
  change |f (spatialOf z)|≤_
  exact D.trans (div_le_div_of_nonneg_right (B i j) (sq_nonneg _))

theorem kn_actual_same_written_axes_have_source_epsilon_r_mass_and_time (P:Parameters) (R:ℝ) :
    ∀ε>0,∃S≥R,∀z:E,S<‖spatialOf z‖→
      (∀i j:Ix4,‖spatialOf z‖*|knActualCompactWrittenMetric P z i j-decayMonopole P.M z i j|<ε)∧
      |knActualCompactWrittenMetric P z 0 0+1|<ε := by
  intro ε ε₀
  obtain ⟨D,D₁,C,C₀,H⟩:=kn_actual_same_compact_cartesian_one_uniform_zeroth_mass_remainder P
  let S:=max R (max D ((2*P.M+C+1)/ε))
  refine ⟨S,le_max_left _ _,fun z Z=>?_⟩
  let r:=‖spatialOf z‖
  have DZ:D<r:=(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt Z)
  have K:(2*P.M+C+1)/ε<r:=(le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt Z)
  have r₁:1<r:=D₁.trans_lt DZ
  have r₀:0<r:=zero_lt_one.trans r₁
  have epsR : (2*P.M+C+1)/r<ε:=by
    have J:2*P.M+C+1<r*ε:=(div_lt_iff₀ ε₀).mp K
    exact (div_lt_iff₀ r₀).mpr (by simpa only [mul_comm] using J)
  constructor
  · intro i j
    have F:=mul_le_mul_of_nonneg_left (H z DZ i j) r₀.le
    calc
      _≤r*(C/r^2):=F
      _=C/r:=by field_simp [r₀.ne']
      _≤(2*P.M+C+1)/r:=div_le_div_of_nonneg_right (by linarith only [P.mass_pos]) r₀.le
      _<ε:=epsR
  · have O : knActualCompactWrittenMetric P z 0 0+1=
        (knActualCompactWrittenMetric P z 0 0-decayMonopole P.M z 0 0)+2*P.M/r:=by
      unfold decayMonopole eta
      simp only [ite_true]
      change knActualCompactWrittenMetric P z 0 0+1=
        knActualCompactWrittenMetric P z 0 0-(-1+2*P.M/r)+2*P.M/r
      ring
    have mass:0≤2*P.M/r:=div_nonneg (by linarith only [P.mass_pos]) r₀.le
    rw [O]
    calc
      _≤|knActualCompactWrittenMetric P z 0 0-decayMonopole P.M z 0 0|+|2*P.M/r|:=abs_add_le _ _
      _≤C/r^2+2*P.M/r:=by rw [abs_of_nonneg mass]; exact add_le_add (H z DZ 0 0) le_rfl
      _≤C/r+2*P.M/r:=add_le_add (div_le_div_of_nonneg_left C₀.le r₀ (by nlinarith only [r₀,r₁])) le_rfl
      _≤(2*P.M+C+1)/r:=by rw [←add_div]; exact div_le_div_of_nonneg_right (by ring_nf; linarith) r₀.le
      _<ε:=epsR

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_compact_cartesian_one_uniform_zeroth_mass_remainder
#print axioms EMClassification.KNConverse.kn_actual_same_written_axes_have_source_epsilon_r_mass_and_time
