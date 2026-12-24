import C30RTod5TheOriginalHarmonicLogReceivingChartPaysTheActualSpatialProjectionAndFirstDerivativeInTheSameCartesianAxes

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

theorem c30rTod5_the_true_harmonic_log_receiver_pays_the_actual_second_cartesian_derivatives_in_the_literal_four_coordinate_columns
    (f:V→ℝ)(O:Set V)(Oo:IsOpen O)(fs:ContDiffOn ℝ ∞ f O)
    (z:E)(zp:0<axisRead 1 z)(Z:c30rTod5HarmonicLogSpatialReceiver z∈O):
    let ζ:=c30rTod5HarmonicLogSpatialReceiver
    let c:=c30rTod5HarmonicLogSpatialLeg
    (∀j:Ix4,fderiv ℝ (fun w:E=>fderiv ℝ (f∘ζ) w (eAxis 0)) z (eAxis j)=0) ∧
    ∀(i:Ix3)(j:Ix4),
      fderiv ℝ (fun w:E=>fderiv ℝ (f∘ζ) w (eAxis i.succ)) z (eAxis j)=
        fderiv ℝ (fun w:E=>c w i) z (eAxis j)*graphDir (endUnitAxis i) f (ζ z)+
        c z i * Fin.cases (0:ℝ) (fun k:Ix3=>c z k * graphDir (endUnitAxis k)
          (graphDir (endUnitAxis i) f) (ζ z)) j:=by
  intro ζ c
  let Pos:Set E:={w:E|0<axisRead 1 w}
  have Po:IsOpen Pos:=isOpen_Ioi.preimage (axisRead 1).continuous
  have ζS:ContDiffOn ℝ ∞ ζ Pos:=
    (c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape z zp).2.1
  let D:=Pos∩ζ⁻¹' O
  have Do:IsOpen D:=ζS.continuousOn.isOpen_inter_preimage Po Oo
  have zD:z∈D:=⟨zp,Z⟩
  have first (w:E)(W:w∈D):=
    c30rTod5_the_cartesian_coefficient_in_the_same_log_room_reads_its_exact_time_and_spatial_first_derivatives
      f w W.1 ((fs.contDiffAt (Oo.mem_nhds W.2)).differentiableAt (by simp))
  have first₀:(fun w:E=>fderiv ℝ (f∘ζ) w (eAxis 0))=ᶠ[𝓝 z](fun _:E=>(0:ℝ)):=
    (Do.eventually_mem zD).mono (fun w hw=>(first w hw).1)
  refine ⟨fun j=>by rw [first₀.fderiv_eq]; simp,?_⟩
  intro i j
  let v:V→ℝ:=graphDir (endUnitAxis i) f
  have vS:ContDiffOn ℝ ∞ v O:=(fs.fderiv_of_isOpen Oo (m:=∞) (by simp)).clm_apply contDiffOn_const
  have vd:DifferentiableAt ℝ v (ζ z):=(vS.contDiffAt (Oo.mem_nhds Z)).differentiableAt (by simp)
  have ζd:DifferentiableAt ℝ ζ z:=
    (ζS.contDiffAt (Po.mem_nhds zp)).differentiableAt (by simp)
  have cd:DifferentiableAt ℝ (fun w:E=>c w i) z:=by
    by_cases I:i=0
    · subst i
      simp only [c,c30rTod5HarmonicLogSpatialLeg,if_pos rfl]
      exact ((axisRead 1).differentiableAt).inv zp.ne'
    · simp [c,c30rTod5HarmonicLogSpatialLeg,I]
  have e:(fun w:E=>fderiv ℝ (f∘ζ) w (eAxis i.succ))=ᶠ[𝓝 z](fun w:E=>c w i*v (ζ w)):=
    (Do.eventually_mem zD).mono (fun w hw=>(first w hw).2 i)
  have vread:fderiv ℝ (v∘ζ) z (eAxis j)=
      Fin.cases (0:ℝ) (fun k:Ix3=>c z k*graphDir (endUnitAxis k) v (ζ z)) j:=by
    have T:=c30rTod5_the_cartesian_coefficient_in_the_same_log_room_reads_its_exact_time_and_spatial_first_derivatives v z zp vd
    induction j using Fin.cases with
    | zero=>exact T.1
    | succ k=>exact T.2 k
  have d := (cd.hasFDerivAt.mul (vd.comp z ζd).hasFDerivAt).fderiv
  change fderiv ℝ (fun w:E=>c w i*v (ζ w)) z=_ at d
  rw [e.fderiv_eq,d,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  change c z i * fderiv ℝ (v∘ζ) z (eAxis j)+_ =_
  rw [vread]
  change c z i * _+v (ζ z)*_=_*v (ζ z)+c z i*_
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_harmonic_log_receiver_pays_the_actual_second_cartesian_derivatives_in_the_literal_four_coordinate_columns
