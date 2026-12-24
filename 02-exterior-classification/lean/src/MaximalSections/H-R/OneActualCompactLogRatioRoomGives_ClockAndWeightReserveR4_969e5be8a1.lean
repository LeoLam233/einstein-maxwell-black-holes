import C30RTod5TheTrueCartesianFlatFarEndInItsLogarithmicRatioRoomPaysTheSameThreeWallClockBeforeAnyCofinalOldGraphDerivative
import C30RTod5TheActualWholeCompactFamilyOfAngularCentersPaysOneTrueShrinkingSpacetimeAngleReserveWithoutChangingItsFixedPhysicalClockR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => (Ix4→Ix4→ℝ)
local notation "V" => (W×E)
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- A single compact coefficient bank gives a strict comparison time
on the whole genuine buffered ratio room. The tensor may be any actual
harmonic recut close in value to the flat log-coordinate tensor. All
derivative requirements refer to that actual tensor, not to a family
with fictitious smoothness at reciprocal radius zero. -/
theorem c30rTod5_the_same_fixed_harmonic_log_wall_clock_has_a_uniform_open_pressure_and_weighted_reserve_for_the_actual_far_metric
    (B:ℝ)(Bp:0≤B)(K:Set E)(Kc:IsCompact K)(kr:∀z∈K,0<axisRead 1 z):
    let φ:=c30rTod5TrueRectangularLogWallClock (1/4) (1/4) (B+1)
    ∃η>0,∃a b C L:ℝ,0≤a∧0≤b∧0≤C∧0<L ∧
      ∀(G:Cov2)(A:ℝ),0≤A→
      (∀z∈K,∀i j,|G z i j-c30rTod5FlatHarmonicLogRatioMetric z i j|≤η)→
      (∀z∈K,∀i v j,|graphMetricD G z (eAxis v) i j|≤A)→
      (∀z∈K,∀i w v j,|graphMetricDD G z (eAxis v) (eAxis w) i j|≤A)→
      ∀z∈K,(G z).det<0 ∧ G z 0 0<0 ∧
        C30RLead14OriginalWeightedReserve G φ z (max a A) b C L:=by
  intro φ
  let Pos:Set E:={z|0<axisRead 1 z}
  have Po:IsOpen Pos:=isOpen_Ioi.preimage (axisRead 1).continuous
  have φC:ContDiffOn ℝ ∞ φ Pos:=
    (c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
      B (1/4) (1/4) Bp (by norm_num) (by norm_num) (eAxis 1) (by simp [axisRead,eAxis])).1
  let F:W→Cov2:=fun M _=>Matrix.of M
  let f:V→Mat:=fun q=>F q.1 q.2
  let Δ:V→ℝ:=fun q=>(f q).det
  let q:V→ℝ:=fun p=>graphActualClockSquare (F p.1) φ p.2
  let Ω:Set V:=(Prod.snd ⁻¹' Pos)∩(Δ ⁻¹' Iio 0)∩{p:V|f p 0 0<0}
  have coeff (i j:Ix4):ContDiff ℝ ∞ (fun p:V=>f p i j):=by
    change ContDiff ℝ ∞ (fun p:V=>p.1 i j)
    have S : ContDiff ℝ ∞ (fun p:V=>p.1) := contDiff_fst
    exact contDiff_pi.mp (contDiff_pi.mp S i) j
  have dc:Continuous Δ:=
    continuousOn_univ.mp (actualMatrix_det_contDiffOn (Set.univ:Set V) f (fun i j=>(coeff i j).contDiffOn)).continuousOn
  have Ωo:IsOpen Ω:=((Po.preimage continuous_snd).inter (isOpen_Iio.preimage dc)).inter
    (isOpen_lt (coeff 0 0).continuous continuous_const)
  have Ωd (p:V)(hp:p∈Ω):(f p).det≠0:=(show Δ p<0 from hp.1.2).ne
  have cov (i:Ix4):ContDiffOn ℝ ∞ (fun p:V=>graphActualClockCovector φ p.2 i) Ω:=
    (((φC.fderiv_of_isOpen Po (m:=∞) (by simp)).clm_apply
      (contDiffOn_const (c:=eAxis i))).comp contDiff_snd.contDiffOn (fun p hp=>hp.1.1))
  have inv (i j:Ix4):ContinuousOn (fun p:V=>(f p)⁻¹ i j) Ω:=
    (actualMatrix_inverse_coefficient_contDiffOn Ω f (fun i j=>(coeff i j).contDiffOn) Ωd i j).continuousOn
  have qc:ContinuousOn q Ω:=by
    change ContinuousOn (fun p:V=> -dotProduct (graphActualClockCovector φ p.2)
      ((f p)⁻¹ *ᵥ (graphActualClockCovector φ p.2))) Ω
    simp only [Matrix.mulVec,dotProduct]
    exact (continuousOn_finset_sum _ (fun i _=>(cov i).continuousOn.mul
      (continuousOn_finset_sum _ (fun j _=>(inv i j).mul (cov j).continuousOn)))).neg
  let S:=Ω∩q⁻¹' Ioi (0:ℝ)
  have So:IsOpen S:=qc.isOpen_inter_preimage Ωo isOpen_Ioi
  let flat: E→V:=fun z=>((fun i j=>c30rTod5FlatHarmonicLogRatioMetric z i j),z)
  have inverseC:ContinuousOn (fun z:E=>(axisRead 1 z)⁻¹) Pos:=
    (axisRead 1).continuous.continuousOn.inv₀ (fun z hz=>(show 0<axisRead 1 z from hz).ne')
  have flatC:ContinuousOn flat Pos:=by
    refine (continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>?_))).prodMk continuousOn_id
    change ContinuousOn (fun z:E=>c30rTod5FlatHarmonicLogRatioMetric z i j) Pos
    fin_cases i <;> fin_cases j <;>
      simp [c30rTod5FlatHarmonicLogRatioMetric,Matrix.diagonal_apply] <;>
      first | exact continuousOn_const | exact (inverseC.mul inverseC).congr (by intro x hx; simp only [Pi.mul_apply]; field_simp [(show 0<axisRead 1 x from hx).ne'] <;> ring)
  let K₀:=flat '' K
  have K₀c:IsCompact K₀:=Kc.image_of_continuousOn (flatC.mono kr)
  have K₀S:K₀⊆S:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨det,_,p⟩:=
      c30rTod5_the_flat_harmonic_reference_in_its_log_ratio_coordinates_pays_the_actual_three_wall_clock_without_a_width_cycle
        B Bp z (kr z hz)
    have g₀:c30rTod5FlatHarmonicLogRatioMetric z 0 0= -1:=rfl
    refine ⟨⟨⟨kr z hz,det⟩,?_⟩,?_⟩
    · change c30rTod5FlatHarmonicLogRatioMetric z 0 0<0
      rw [g₀];norm_num
    · change 0<graphActualClockSquare (fun _=>c30rTod5FlatHarmonicLogRatioMetric z) φ z
      have h:graphActualClockSquare (fun _=>c30rTod5FlatHarmonicLogRatioMetric z) φ z=
          graphActualClockSquare c30rTod5FlatHarmonicLogRatioMetric φ z:=rfl
      rw [h]
      exact (by norm_num : (0:ℝ)<13/16).trans_le p
  obtain ⟨η,ep,inc⟩:=K₀c.exists_cthickening_subset_open So K₀S
  let K₁: Set V := (fun x:V×V=>x.1+x.2) '' (K₀×ˢclosedBall (0:V) η)
  have K₁c:IsCompact K₁:=(K₀c.prod (isCompact_closedBall _ _)).image continuous_add
  have K₁S:K₁⊆S:=by
    rintro _ ⟨⟨x,h⟩,⟨hx,H⟩,rfl⟩
    apply inc
    apply mem_cthickening_of_dist_le (x+h) x η K₀ hx
    change dist (x+h) x≤η
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa only [mem_closedBall,dist_zero_right] using H
  obtain ⟨a,b,C,L,ap,bp,Cp,Lp,reg⟩:=
    c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_even_with_variable_center_of_the_true_receiving_room
      F φ S K₁ So K₁c K₁S (fun i j=>(coeff i j).contDiffOn)
      (fun p hp=>isUnit_iff_ne_zero.mpr (Ωd p hp.1))
      (φC.comp contDiffOn_snd (fun p hp=>hp.1.1.1)) (fun _ hp=>hp.2)
  refine ⟨η,ep,a,b,C,L,ap,bp,Cp,Lp,?_⟩
  intro G A A0 close d₁ d₂ z hz
  let p:V:=((fun i j=>G z i j),z)
  let v:V:=((fun i j=>G z i j-c30rTod5FlatHarmonicLogRatioMetric z i j),0)
  have nv:‖v‖≤η:=by
    have x:‖v.1‖≤η:= (pi_norm_le_iff_of_nonneg ep.le).mpr fun i=>
      (pi_norm_le_iff_of_nonneg ep.le).mpr fun j=>by
        simpa only [v,Real.norm_eq_abs] using close z hz i j
    change max ‖v.1‖ ‖(0:E)‖≤η
    rw [norm_zero];exact max_le x ep.le
  have id:flat z+v=p:=by
    apply Prod.ext
    · funext i j
      change c30rTod5FlatHarmonicLogRatioMetric z i j+(G z i j-c30rTod5FlatHarmonicLogRatioMetric z i j)=_
      ring
    · exact add_zero _
  have pK:p∈K₁:=⟨(flat z,v),⟨⟨z,hz,rfl⟩,by simpa [mem_closedBall,dist_zero_right] using nv⟩,id⟩
  have ps:=K₁S pK
  have h:=reg p pK
  have main:(F p.1 z)=G z:=rfl
  rcases h with ⟨_,_,_,_,Q₀,A₀,B₀,_,_,C₀,C₁,C₂⟩
  refine ⟨ps.1.1.2,ps.1.2,le_max_of_le_left ap,bp,Cp,Lp,?_ ,?_,?_,?_,?_,C₀,C₁,C₂⟩
  · exact Q₀
  · intro i j
    exact (A₀ i j).trans (le_max_left _ _)
  · exact B₀
  · exact fun i v j=>(d₁ z hz v i j).trans (le_max_right _ _)
  · exact fun i w v j=>(d₂ z hz v w i j).trans (le_max_right _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_fixed_harmonic_log_wall_clock_has_a_uniform_open_pressure_and_weighted_reserve_for_the_actual_far_metric
