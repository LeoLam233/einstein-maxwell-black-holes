import TOD2_FORWARD_KN_ACTUAL_COMPLETE_ROUND_INVERSE_METRIC_IS_THE_NATIVE_Q_METRIC_IN_ITS_OWN_TRUE_LATITUDE_FRAME_M28
import TOD2_FORWARD_KN_ACTUAL_TRUE_MASS_DILATION_OF_THE_ORIGINAL_ROUND_INVERSE_PRESERVES_ALL_METRIC_AND_COMPLEX_FARADAY_COMPONENTS_M29

/-! The literal inverse-rotation components on the unit-mass tangent
columns equal the dimensionful Q rows. Input consists of the true
unit-mass inverse formulas, not of equality to the published tensors. -/
namespace EMClassification.Tod3.Recovery
open Set Function Inverse KNConverse
open scoped ContDiff Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
local notation "E" => SpaceTimeModel

def knActualUndoMassPolarVelocity (m:ℝ) (u:V4):V4:=![u 0/m,u 1/m,u 2,u 3]

theorem kn_actual_original_round_mass_and_its_inverse_true_coordinate_velocities_cancel
    (m:ℝ) (mp:0<m) (v:V4):knActualDimensionalPolarVelocity m (knActualUndoMassPolarVelocity m v)=v := by
  funext i
  fin_cases i
  · change m*(v 0/m)=v 0
    field_simp
  · change m*(v 1/m)=v 1
    field_simp
  · rfl
  · rfl

theorem kn_actual_original_mass_unit_and_actual_nonpolar_inverse_recover_both_dimensional_writes
    (m a β d γ:ℝ) (mp:0<m) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1) :
    let p:=knActualRoundParameters m a β d mp a0 unit
    let P:=p.toPhysicalConverse
    ∀(x:knActualNativeQRoom (knExteriorOpenRadial P)) (i j:Ix4),
      let r:=axisRead 1 x.val/m
      let θ:=Real.arccos (-(axisRead 2 x.val))
      let s:=knActualPositiveLatRadius (axisRead 2 x.val)
      let v:=knActualUndoMassPolarVelocity m (knActualOriginalRoundLatitudePolarVelocity s (eAxis i))
      let w:=knActualUndoMassPolarVelocity m (knActualOriginalRoundLatitudePolarVelocity s (eAxis j))
      let Z:=(β:ℂ)*(knU r a (Real.cos θ))^2*knWedges r a (Real.sin θ) v w
      let Δ:=(r-1)^2-d^2
      0<r ∧ 0<Δ ∧
      m^2*knMetric Δ r a (Real.cos θ) (Real.sin θ) v w=actualKNWrittenMetric P x.val i j ∧
      m*(Real.cos γ*Z.re+Real.sin γ*Z.im)=knActualExplicitQFaraday P.spin (p.electric*Real.cos γ) (p.electric*Real.sin γ) x.val i j := by
  intro p P x i j r θ s v w Z Δ
  have Q:=x.property.2
  have rs:outer P<axisRead 1 x.val:=x.property.1
  have gap:=kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin m a β d mp a0 d0 unit
  have rb:m+m*d<axisRead 1 x.val:=by rwa [p.actual_converse_has_published_root,gap.1] at rs
  have r₀:1+d<r:= (lt_div_iff₀ mp).mpr (by linarith only [rb,mul_add m 1 d,mul_comm (1+d) m])
  have rp:0<r:=by linarith only [r₀,d0]
  have dp:0<Δ:=by
    have u:0<r-1-d:=by linarith only [r₀]
    have t:0<r-1+d:=by linarith only [r₀,d0]
    nlinarith only [mul_pos u t]
  have rread:m*r=axisRead 1 x.val:=by change m*(axisRead 1 x.val/m)=_;field_simp
  have sp:P.spin=m*a:=rfl
  have ep:p.electric=m*β:=rfl
  have dre:radialDelta P (axisRead 1 x.val)=m^2*Δ:=by
    rw [p.actual_converse_has_published_delta,←rread,←show 1+(r-1)=r by ring]
    exact gap.2.2.2 (r-1)
  let V:=knActualOriginalRoundLatitudePolarVelocity s (eAxis i)
  let W:=knActualOriginalRoundLatitudePolarVelocity s (eAxis j)
  have mv:knActualDimensionalPolarVelocity m v=V:=kn_actual_original_round_mass_and_its_inverse_true_coordinate_velocities_cancel m mp V
  have mw:knActualDimensionalPolarVelocity m w=W:=kn_actual_original_round_mass_and_its_inverse_true_coordinate_velocities_cancel m mp W
  obtain ⟨metric,faraday⟩:=kn_actual_reinstating_mass_on_the_actual_round_inverse_has_the_correct_full_spacetime_and_Maxwell_weights
    m Δ r a (Real.cos θ) (Real.sin θ) β mp dp rp v w
  rw [mv,mw,rread,←sp,←dre] at metric
  rw [mv,mw,rread,←sp,←ep] at faraday
  have pr:0<axisRead 1 x.val:=rread ▸ mul_pos mp rp
  have g:=kn_actual_recovered_round_metric_on_the_true_polar_columns_is_the_original_native_latitude_metric P x.val Q pr i j
  have f:=(kn_actual_both_oriented_Maxwell_rows_of_the_recognized_round_inverse_read_the_same_native_Q_axes P p.electric γ x.val Q pr i j).1
  change _=knActualExplicitQFaraday P.spin (p.electric*Real.cos γ) (p.electric*Real.sin γ) x.val i j at f
  have e:((p.electric:ℂ)*(knU (axisRead 1 x.val) P.spin (Real.cos θ))^2*
    knWedges (axisRead 1 x.val) P.spin (Real.sin θ) V W)=(m:ℂ)*Z:=faraday
  rw [e] at f
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at f
  refine ⟨rp,dp,metric.symm.trans g,?_⟩
  calc
    _=Real.cos γ*(m*Z.re)+Real.sin γ*(m*Z.im):=by ring
    _=_:=f

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_mass_unit_and_actual_nonpolar_inverse_recover_both_dimensional_writes
