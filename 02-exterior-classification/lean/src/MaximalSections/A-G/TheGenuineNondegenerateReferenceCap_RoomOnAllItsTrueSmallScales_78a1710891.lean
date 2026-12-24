import C30RTod5TheAlreadyChosenOriginalRadialWallKeepsAnAdditionalUniformTwoAngularApertureOnItsSameReferenceScreenR4
import C30RTod5TheActualIndependentRindlerWallsHaveTheirLiteralPhysicalComparisonClockCovectorsOnTheWholeGenuineOpenPositiveRatioRoom
import C30RTod5TheActualWholeCompactFamilyOfAngularCentersPaysOneTrueShrinkingSpacetimeAngleReserveWithoutChangingItsFixedPhysicalClockR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Metric ContinuousLinearMap Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Ang" => (ℝ×ℝ)
local notation "Bilin" => (Ang→L[ℝ]Ang→L[ℝ]ℝ)

def c30rTod5ClosedRectangularPhysicalComparisonBox (B R A:ℝ):Set E:=
    {z|axisRead 0 z∈Icc (-B) B ∧ axisRead 1 z∈Icc (Real.exp (-R)) (Real.exp R) ∧
      axisRead 2 z∈Icc (-A) A ∧ axisRead 3 z∈Icc (-A) A}

theorem c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots (B R A:ℝ):
    IsCompact (c30rTod5ClosedRectangularPhysicalComparisonBox B R A):=by
  let box:Ix4→Set ℝ:=![Icc (-B) B,Icc (Real.exp (-R)) (Real.exp R),Icc (-A) A,Icc (-A) A]
  let L:(Ix4→ℝ)→E:=WithLp.toLp 2
  have bc:∀i:Ix4,IsCompact (box i):=by intro i;fin_cases i <;> exact isCompact_Icc
  have cm:= (isCompact_univ_pi bc).image (PiLp.continuous_toLp 2 (fun _ : Ix4=>ℝ))
  have identity:c30rTod5ClosedRectangularPhysicalComparisonBox B R A=L '' (Set.univ.pi box):=by
    ext z
    constructor
    · intro p
      refine ⟨fun i=>axisRead i z, mem_pi.mpr ?_, ?_⟩
      · intro i _
        change axisRead 0 z∈Icc (-B) B ∧ axisRead 1 z∈Icc (Real.exp (-R)) (Real.exp R) ∧
          axisRead 2 z∈Icc (-A) A ∧ axisRead 3 z∈Icc (-A) A at p
        fin_cases i
        · exact p.1
        · exact p.2.1
        · exact p.2.2.1
        · exact p.2.2.2
      · apply PiLp.ext
        intro i
        rfl
    · rintro ⟨p,hp,rfl⟩
      have v(i:Ix4):p i∈box i:=(mem_pi.mp hp) i (mem_univ _)
      exact ⟨v 0,v 1,v 2,v 3⟩
  rw [identity]
  exact cm

/-- For the genuine positive-gravity angular zoom the order is now fixed:
radial aperture, radial box, angular aperture, angular box, physical scale.
The temporal clock reserve and derivative bounds therefore remain uniform
as the comparison rooms shrink toward every genuinely marked finite angle. -/
theorem c30rTod5_the_same_nondegenerate_material_screen_and_angular_blowup_pay_all_true_ambient_weighted_angle_prices_on_their_actual_rectangular_buffers
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (K V:Set X)(kc:IsCompact K)(vo:IsOpen V)(kv:K⊆V)
    (α:X→ℝ)(γ:X→Bilin)(B κ:ℝ)(Bp:0≤B)(kp:0<κ)
    (ap:∀x∈K,0<α x)(sy:∀x∈K,∀u v:Ang,γ x u v=γ x v u)
    (po:∀x∈K,∀u:Ang,u≠0→0<γ x u u)
    (as:ContDiffOn ℝ ∞ α V)(bs:∀u v:Ang,ContDiffOn ℝ ∞ (fun x=>γ x u v) V)
    (G:(ℝ×X)→Cov2)(O:Set ((ℝ×X)×E))(Oo:IsOpen O)
    (Z:∀x∈K,∀z:E,0<axisRead 1 z→((0,x),z)∈O)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun q:(ℝ×X)×E=>G q.1 q.2 i j) O)
    (zero:∀x∈K,∀z:E,0<axisRead 1 z→
      G (0,x) z=actualUnequalRindlerStaticFourGram (α x) 1 1 κ (axisRead 1 z) (γ x)):
    let cr:=(2*κ)⁻¹
    let R:=1+(2*B+2)/cr
    ∃ ca>0,let A:=1+(2*B+2)/ca
    ∃ε₀>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
      ∀ε∈Icc (0:ℝ) ε₀,∀x∈K,∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
        ((ε,x),z)∈O ∧ IsUnit (G (ε,x) z).det ∧
        C30RLead14OriginalWeightedReserve (G (ε,x)) φ z a b C L:=by
  intro cr R
  have CP:0<cr:=inv_pos.mpr (by positivity)
  have Rpos:0<R:=add_pos zero_lt_one (div_pos (by linarith only [Bp]) CP)
  obtain ⟨ca,caP,aperture⟩:=
    c30rTod5_the_actual_fixed_radial_aperture_leaves_a_common_angular_wall_aperture_before_any_angular_width_or_physical_scale
      K V kc vo kv α γ κ (Real.exp (-R)) (Real.exp R) kp (Real.exp_pos _) ap sy po as bs
  let A:=1+(2*B+2)/ca
  have AP:0<A:=add_pos zero_lt_one (div_pos (by linarith only [Bp]) caP)
  let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
  let Q:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
  have Qc:IsCompact Q:=c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A
  have rQ(z:E)(hz:z∈Q):0<axisRead 1 z:=(Real.exp_pos _).trans_le hz.2.1.1
  let V₀:=O∩{q:(ℝ×X)×E|0<axisRead 1 q.2}
  have V₀o:IsOpen V₀:=Oo.inter (isOpen_Ioi.preimage ((axisRead 1).continuous.comp continuous_snd))
  have φs:ContDiffOn ℝ ∞ φ {q:E|0<axisRead 1 q}:=by
    have f:=c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
      B cr ca Bp CP caP (eAxis 1) (by simp [axisRead,eAxis])
    exact f.1
  have D(x:X)(hx:x∈K)(z:E)(hz:z∈Q):
      (G (0,x) z).det<0 ∧ 0<graphActualClockSquare (G (0,x)) φ z:=by
    have c:=c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
      B cr ca Bp CP caP z (rQ z hz)
    dsimp only at c
    have M:=aperture x hx (axisRead 1 z) hz.2.1
      (-deriv (c30rTod5CenteredRealFixedLogOrAngleWall cr) (Real.log (axisRead 1 z))) c.2.1
      (-deriv (c30rTod5CenteredRealFixedLogOrAngleWall ca) (axisRead 2 z))
      (-deriv (c30rTod5CenteredRealFixedLogOrAngleWall ca) (axisRead 3 z)) c.2.2.1 c.2.2.2.1
    refine ⟨?_,?_⟩
    · rw [zero x hx z (rQ z hz)]
      exact M.1
    · change 0< -dotProduct (graphActualClockCovector φ z) ((G (0,x) z)⁻¹ *ᵥ graphActualClockCovector φ z)
      rw [zero x hx z (rQ z hz),c.2.2.2.2.1]
      exact M.2
  obtain ⟨ε₀,ep,a,b,C,L,a0,b0,c0,l0,W⟩:=
    c30rTod5_the_actual_rindler_or_harmonic_zoom_pays_uniform_written_angle_reserve_on_one_compact_family_of_original_angular_centers
      G φ V₀ V₀o (K×ˢQ) (kc.prod Qc) (fun p H=>⟨Z p.1 H.1 p.2 (rQ p.2 H.2),rQ p.2 H.2⟩)
      (fun i j=>(gs i j).mono inter_subset_left)
      (φs.comp contDiffOn_snd (fun _ h=>h.2))
      (fun p H=>(D p.1 H.1 p.2 H.2).1.ne) (fun p H=>(D p.1 H.1 p.2 H.2).2)
  exact ⟨ca,caP,ε₀,ep,a,b,C,L,Rpos,AP,a0,b0,c0,l0,fun ε he x hx z hz=>
      ⟨(W ε he (x,z) ⟨hx,hz⟩).1.1,(W ε he (x,z) ⟨hx,hz⟩).2⟩⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_nondegenerate_material_screen_and_angular_blowup_pay_all_true_ambient_weighted_angle_prices_on_their_actual_rectangular_buffers
