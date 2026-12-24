import TOD2_FORWARD_KN_ACTUAL_GENUINE_REGISTERED_PAIRED_COST_AND_THREE_PHYSICAL_RADIAL_ELECTRIC_READS_GIVE_BOTH_ROUND_MAXWELL_FORMS_M34
import integration_tod3.RecoveryActualRoundCompactStrips

/-! The three normal electric entries do not have to be put in by
hand. u=log(p+N), p=r-1 and N=sqrt(p²-d²), so du=dr/N with
the very original end clock, throughout either positive-radius branch. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel

def knActualUnitRoundLapse (d r:ℝ):ℝ:=Real.sqrt ((r-1)^2-d^2)
def knActualUnitRoundLogPotential (d r:ℝ):ℝ:=Real.log ((r-1)+knActualUnitRoundLapse d r)
def knActualUnitRoundConeRadius (d r:ℝ):ℝ:=actualRoundLapseRadius d (r-1) (knActualUnitRoundLapse d r)

theorem kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives
    (d r:ℝ) (d0:0≤d) (rd:d<r-1):
    let N:=knActualUnitRoundLapse d r
    0<N ∧ HasDerivAt (knActualUnitRoundLapse d) ((r-1)/N) r ∧
      HasDerivAt (knActualUnitRoundLogPotential d) N⁻¹ r ∧
      HasDerivAt (knActualUnitRoundConeRadius d) (knActualUnitRoundConeRadius d r/N) r := by
  intro N
  have pp:0<r-1:=d0.trans_lt rd
  have gap:0<(r-1)^2-d^2:=by nlinarith only [mul_pos (sub_pos.mpr rd) (add_pos_of_pos_of_nonneg pp d0)]
  have np:0<N:=Real.sqrt_pos.mpr gap
  have pD:HasDerivAt (fun s:ℝ=>s-1) 1 r:=(hasDerivAt_id r).sub_const 1
  have NN:HasDerivAt (knActualUnitRoundLapse d) ((r-1)/N) r:=by
    have h:=(((pD.pow 2).sub_const (d^2)).sqrt gap.ne')
    convert h using 1 <;> first | rfl | (dsimp [knActualUnitRoundLapse,N] at *;field_simp)
  have sum:HasDerivAt (fun s:ℝ=>s-1+knActualUnitRoundLapse d s) (1+(r-1)/N) r:=pD.add NN
  have non:0<r-1+N:=add_pos pp np
  have log:HasDerivAt (knActualUnitRoundLogPotential d) N⁻¹ r:=by
    have h:=sum.log non.ne'
    convert h using 1 <;> first | rfl | (change N⁻¹=(1+(r-1)/N)/(r-1+N);field_simp;ring)
  have rad:HasDerivAt (knActualUnitRoundConeRadius d) (knActualUnitRoundConeRadius d r/N) r:=by
    have h:=sum.div_const (actualRoundLapseScale d)
    convert h using 1 <;> first | rfl | (change ((r-1+N)/actualRoundLapseScale d)/N=(1+(r-1)/N)/actualRoundLapseScale d;field_simp [(actual_round_lapse_scale_positive d).ne'];ring)
  exact ⟨np,NN,log,rad⟩

theorem kn_actual_genuine_scalar_radial_electric_law_of_one_original_polar_chart_supplies_all_three_normal_rows
    (d:ℝ) (d0:0≤d) (y:E) (rd:d<axisRead 1 y-1) (u:E→ℝ) (E₂:(Ix4→ℝ)→ℝ)
    (native:u=ᶠ[𝓝 y](fun z=>knActualUnitRoundLogPotential d (axisRead 1 z)))
    (field:∀i:Ix3,E₂ (frameUnit i.succ)=fderiv ℝ u y (eAxis i.succ)):
    ∀i:Ix3,axisRead 1 (eAxis i.succ)=knActualUnitRoundLapse d (axisRead 1 y)*E₂ (frameUnit i.succ) := by
  let N:=knActualUnitRoundLapse d (axisRead 1 y)
  obtain ⟨np,_,logD,_⟩:=kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (axisRead 1 y) d0 rd
  have deriv:=logD.comp_hasFDerivAt y (axisRead 1).hasFDerivAt
  have jets:fderiv ℝ u y=N⁻¹ • axisRead 1:=native.fderiv_eq.trans deriv.fderiv
  intro i
  rw [field,jets]
  change _=N*(N⁻¹*axisRead 1 (eAxis i.succ))
  rw [←mul_assoc,mul_inv_cancel₀ (show N≠0 from np.ne'),one_mul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_genuine_scalar_radial_electric_law_of_one_original_polar_chart_supplies_all_three_normal_rows
