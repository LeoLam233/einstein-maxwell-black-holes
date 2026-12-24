import C30RTod5TheGenuineNondegenerateReferenceCapPaysOneCompleteIndependentAngularAndRadialWeightedAngleRoomOnAllItsTrueSmallScales
import C30RSeatEndsTheTrueUnequalRindlerBlowupOfASignedDoubleNormalAxisWithItsOwnPositiveAngularMetricIsTheActualStaticComparisonFourTensorWithoutChoosingAnotherScreenR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Metric ContinuousLinearMap Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Ang" => (ℝ×ℝ)
local notation "Bilin" => (Ang→L[ℝ]Ang→L[ℝ]ℝ)
local notation "Z" => ((ℝ×Ang)×E)

def c30rTod5NativePositiveRindlerWeightedZoom (g:Cov2)(μ ν κ:ℝ)(p:ℝ×Ang)(z:E):Matrix Ix4 Ix4 ℝ:=
    let ψ:=actualTwoRatioRindlerShape μ ν κ
    let Q:=normalizedRindlerShapeJacobian ψ z
    Q.transpose * g (c30rTod5LiftArmScreen p.2+p.1 • ψ z) * Q

/-- The ambient reserve is paid by the genuine signed four-writer, with
its original split axis block and positive angular screen. The original
normal and angular blowup splits out the known positive metric scale
and returns the very same coefficient chart; a virtual foot is never
used as a spacetime point. -/
theorem c30rTod5_each_actual_signed_rindler_room_produces_its_own_uniform_weighted_comparison_at_all_true_scaled_positive_events_in_the_four_native_lines
    (g:Cov2)(O:Set E)(Oo:IsOpen O)(gs:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
    (K V:Set Ang)(kc:IsCompact K)(vo:IsOpen V)(kv:K⊆V)
    (h:Ang→ℝ)(γ:Ang→Bilin)(B μ ν κ:ℝ)(B0:0≤B)(mp:0<μ)(np:0<ν)(kp:0<κ)
    (ho:∀x∈K,c30rTod5LiftArmScreen x∈O)
    (hp:∀x∈K,0<h x)(sy:∀x∈K,∀u v:Ang,γ x u v=γ x v u)(po:∀x∈K,∀u:Ang,u≠0→0<γ x u u)
    (hs:ContDiffOn ℝ ∞ h V)(bs:∀u v:Ang,ContDiffOn ℝ ∞ (fun x=>γ x u v) V)
    (read:∀x∈K,∀i j:Ix4,
      g (c30rTod5LiftArmScreen x) i j=h x/2*(eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)+
        γ x (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3)):
    let ψ:=actualTwoRatioRindlerShape μ ν κ
    let cr:=(2*κ)⁻¹
    let R:=1+(2*B+2)/cr
    ∃ca>0,let A:=1+(2*B+2)/ca
    ∃η>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
      ∀ε∈Ioc (0:ℝ) η,∀x∈K,∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
        let f:=fun y:E=>c30rTod5LiftArmScreen x+ε • ψ y
        let U:=normalizedRindlerShapeJacobian f z
        let G:=c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (ε,x)
        f z∈O ∧ IsUnit (G z).det ∧
        (ε⁻¹^2)•(U.transpose*g (f z)*U)=G z ∧
        C30RLead14OriginalWeightedReserve G φ z a b C L:=by
  intro ψ cr R
  have ps:= (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
  let F:Z→E:=fun q=>c30rTod5LiftArmScreen q.1.2+q.1.1 • ψ q.2
  have center:ContDiff ℝ ∞ c30rTod5LiftArmScreen:=by
    change ContDiff ℝ ∞ (fun v:Ang=>v.1 • eAxis 2+v.2 • eAxis 3)
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have FF:ContDiff ℝ ∞ F:=
    (center.comp (contDiff_snd.comp contDiff_fst)).add ((contDiff_fst.comp contDiff_fst).smul (ps.comp contDiff_snd))
  let O' :=F ⁻¹' O
  have O'o:IsOpen O':=Oo.preimage FF.continuous
  let G:=c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ
  have Γ (i j:Ix4):ContDiffOn ℝ ∞ (fun q:Z=>G q.1 q.2 i j) O':=by
    have raw(k l:Ix4):ContDiffOn ℝ ∞ (fun q:Z=>g (F q) k l) O':=
      (gs k l).comp FF.contDiffOn (fun _ hq=>hq)
    have jac(i j:Ix4):ContDiff ℝ ∞ (fun q:Z=>normalizedRindlerShapeJacobian ψ q.2 i j):=by
      have j₀:ContDiff ℝ ∞ (fun w:E=>fderiv ℝ ψ w (eAxis j)):=
        (ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
      exact (axisRead i).contDiff.comp (j₀.comp contDiff_snd)
    change ContDiffOn ℝ ∞ (fun q:Z=>∑k:Ix4,(∑l:Ix4,
      normalizedRindlerShapeJacobian ψ q.2 l i*g (F q) l k)*normalizedRindlerShapeJacobian ψ q.2 k j) O'
    exact ContDiffOn.sum (fun k _=>(ContDiffOn.sum
      (fun l _=>(jac l i).contDiffOn.mul (raw l k))).mul (jac k j).contDiffOn)
  let α:=fun x=>h x*μ*ν
  have as:ContDiffOn ℝ ∞ α V:=(hs.mul contDiffOn_const).mul contDiffOn_const
  have app (x:Ang)(hx:x∈K):0<α x:=mul_pos (mul_pos (hp x hx) mp) np
  have zero (x:Ang)(hx:x∈K)(z:E):
      G (0,x) z=actualUnequalRindlerStaticFourGram (α x) 1 1 κ (axisRead 1 z) (γ x):=by
    let m:=g (c30rTod5LiftArmScreen x)
    have D:=the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen
      m (h x) (γ x) (hp x hx) (sy x hx) (po x hx) (read x hx)
    have m₀:m 0 1=h x/2:=by rw [show m 0 1=_ from read x hx 0 1];simp [eAxis,show ((0,0):Ang)=0 from rfl]
    have mb:actualRindlerAngularBlock m=!![γ x (1,0) (1,0),γ x (1,0) (0,1);γ x (0,1) (1,0),γ x (0,1) (0,1)]:=by
      ext i j
      change g (c30rTod5LiftArmScreen x) i.succ.succ j.succ.succ=_
      rw [read x hx]
      fin_cases i <;> fin_cases j <;>simp [eAxis]
    have z₀:c30rTod5RindlerStationaryShear 0=1:=by ext i j;fin_cases i <;>fin_cases j <;>rfl
    have same:2*μ*ν*m 0 1=α x:=by rw [m₀];dsimp only [α];ring
    have v:=D.2.2.2 μ ν κ z
    dsimp only at v
    change (normalizedRindlerShapeJacobian ψ z).transpose *
      g (c30rTod5LiftArmScreen x+(0:ℝ) • ψ z) * normalizedRindlerShapeJacobian ψ z=_
    rw [zero_smul,add_zero,v,same,mb]
    simp only [c30rTod5RindlerStationaryPhysicalMatrix,z₀,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
    ext i j;fin_cases i <;>fin_cases j <;>simp
      [c30rTod5RindlerStationaryDiagonal,actualUnequalRindlerStaticFourGram,axisRead] <;>ring
  obtain ⟨ca,caP,η,ep,a,b,C,L,Rpos,Apos,a0,b0,c0,l0,W⟩:=
    c30rTod5_the_same_nondegenerate_material_screen_and_angular_blowup_pay_all_true_ambient_weighted_angle_prices_on_their_actual_rectangular_buffers
      K V kc vo kv α γ B κ B0 kp app sy po as bs G O' O'o (fun x hx z _=>by
        change c30rTod5LiftArmScreen x+(0:ℝ) • ψ z∈O
        simpa using ho x hx)
      Γ (fun x hx z _=>zero x hx z)
  refine ⟨ca,caP,η,ep,a,b,C,L,Rpos,Apos,a0,b0,c0,l0,?_⟩
  intro φ ε he x hx z hz f U g0
  have X:=W ε ⟨he.1.le,he.2⟩ x hx z hz
  refine ⟨X.1,X.2.1,?_,X.2.2⟩
  exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius
    g ψ (c30rTod5LiftArmScreen x) z ε he.1.ne' (ps.contDiffAt.differentiableAt (by simp))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_each_actual_signed_rindler_room_produces_its_own_uniform_weighted_comparison_at_all_true_scaled_positive_events_in_the_four_native_lines
