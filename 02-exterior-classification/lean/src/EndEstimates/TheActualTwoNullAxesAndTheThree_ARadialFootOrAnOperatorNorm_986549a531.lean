import C30RTod6AtOneTrueFixedPositiveRadiusEveryNormalizedFillingGraphInheritsTheUniformReflectedLimitLapseFromPhysicalFirstJetExtraction
import TOD6_HORIZON_WRITTEN_DUAL_EUCLIDEAN_SQUARE_R2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Topology TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.Recovery
open scoped BigOperators Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}

/-- The radial foot of the displayed point has precisely its two material
angular coordinates, in the very same signed co-rotating room. -/
def c30rTod6TheFootInTheActualFiniteGraphRoom (p:V):V:=p-(p 0) • endUnitAxis 0

theorem c30rTod6_the_true_finite_radial_foot_preserves_every_angular_reading_and_its_distance_is_the_actual_radial_slot
 (p:V)(hp:0≤p 0):
 c30rTod6TheFootInTheActualFiniteGraphRoom p 0=0 ∧
 (∀i:Fin 2,c30rTod6TheFootInTheActualFiniteGraphRoom p i.succ=p i.succ) ∧
 ‖p-c30rTod6TheFootInTheActualFiniteGraphRoom p‖=p 0:=by
 have D:p-c30rTod6TheFootInTheActualFiniteGraphRoom p=(p 0) • endUnitAxis 0:=sub_sub_cancel p _
 have en:‖endUnitAxis 0‖=1:=by rw [endUnitAxis_basis];exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one _
 refine ⟨?_,?_,?_⟩
 · simp [c30rTod6TheFootInTheActualFiniteGraphRoom,endUnitAxis]
 · intro i; have neq : (0:Ix3)≠i.succ := (Fin.succ_ne_zero i).symm
   simp [c30rTod6TheFootInTheActualFiniteGraphRoom,endUnitAxis,neq]
 · rw [D,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,en,mul_one]

private theorem tod6_three_true_signed_directional_prices_bound_the_whole_written_covector
 (D:V→L[ℝ]ℝ)(t:ℝ)(tn:0≤t)(h:∀i:Ix3,|D (endUnitAxis i)|≤t):‖D‖≤3*t:=by
 have q(i:Ix3): (D ((EuclideanSpace.basisFun Ix3 ℝ) i))^2≤t^2:=by
   apply sq_le_sq.mpr
   simpa only [endUnitAxis_basis,abs_of_nonneg tn] using h i
 have ss:‖D‖^2≤3*t^2:=by
   rw [horizon_written_dual_euclidean_square,Fin.sum_univ_three]
   nlinarith only [q 0,q 1,q 2]
 have ee:‖D‖^2≤(3*t)^2:=by nlinarith only [ss,sq_nonneg t]
 simpa only [abs_of_nonneg (norm_nonneg D),abs_of_nonneg (mul_nonneg (by norm_num:0≤(3:ℝ)) tn)] using sq_le_sq.mp ee

theorem c30rTod6_the_same_signed_first_jet_gives_both_the_radial_derivative_and_the_full_operator_holder_price_at_its_own_angular_foot
 (w:V→ℝ)(p:V)(W:Set V)(α C:ℝ)(cn:0≤C)(hp:0≤p 0)
 (pm:p∈W)(fm:c30rTod6TheFootInTheActualFiniteGraphRoom p∈W)
 (Hc:∀i,ActualGraphLocalScalarHolderBound W α C (chartDirectional (endUnitAxis i) w)):
 |fderiv ℝ w p (endUnitAxis 0)|≤C ∧
 ‖fderiv ℝ w p-fderiv ℝ w (c30rTod6TheFootInTheActualFiniteGraphRoom p)‖≤(3*C)*(p 0)^α:=by
 let a:=c30rTod6TheFootInTheActualFiniteGraphRoom p
 have dist₀:‖p-a‖=p 0:=(c30rTod6_the_true_finite_radial_foot_preserves_every_angular_reading_and_its_distance_is_the_actual_radial_slot p hp).2.2
 refine ⟨(Hc 0).1 p pm,?_⟩
 let D:=fderiv ℝ w p-fderiv ℝ w a
 have slot(i:Ix3):|D (endUnitAxis i)|≤C*(p 0)^α:=by
   have k:|chartDirectional (endUnitAxis i) w p-chartDirectional (endUnitAxis i) w a|≤C*‖p-a‖^α:=(Hc i).2 p pm a fm
   rw [dist₀] at k; exact k
 have full:=tod6_three_true_signed_directional_prices_bound_the_whole_written_covector D _ (mul_nonneg cn (Real.rpow_nonneg hp α)) slot
 simpa only [mul_assoc] using full

theorem c30rTod6_the_two_positive_physical_null_coordinates_of_the_genuine_graph_pay_its_height_bound_at_the_same_regular_radius
 (μ ν:ℝ)(mp:0<μ)(np:0<ν)(w:V→ℝ)(p:V):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let z:=actualStationaryGraphWrittenInclusion w p
 0<F z 0→0<F z 1→0<p 0 ∧ |w p|≤p 0:=by
 intro F z pa pb
 have a:F z 0=μ*(z 1+z 0):=by simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring
 have b:F z 1=ν*(z 1-z 0):=by simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring
 rw [a] at pa;rw [b] at pb
 have hp:0<p 0+w p:=(mul_pos_iff_of_pos_left mp).mp pa
 have hm:0<p 0-w p:=(mul_pos_iff_of_pos_left np).mp pb
 exact ⟨by linarith only [hp,hm],abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩⟩

/-- On an actual extracted graph, use only the three scalar derivative
prices on the *signed* room. The null coordinates pay |w| ≤ X¹; the
canonical projection pays the distance to the rim without switching to
a zero-time angular label. The resulting observer is the actual unit
normal for g_b and the measured physical time field. -/
theorem c30rTod6_the_actual_extracted_finite_observer_has_an_explicit_base_lapse_from_only_the_three_reflected_slope_prices_and_the_two_original_null_rulers
 {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q)(w:V→ℝ)(p:V)
 (μpos:0<a.μ)(νpos:0<a.ν)(W:Opens V)(pw:p∈W)(footW:c30rTod6TheFootInTheActualFiniteGraphRoom p∈W)
 (wc:ContDiffOn ℝ 1 w W)(zero:∀q∈W,q 0=0→w q=0)
 (t:ℝ→ℝ)(d B α C price margin:ℝ)(dn:0≤d)(bp:0≤B)(ht:|t d|≤B)(ap:0<α)(al:α≤1)(cn:0≤C)
 (Hc:∀i,ActualGraphLocalScalarHolderBound W α C (chartDirectional (endUnitAxis i) w))
 (hg:actualStationaryGraphWrittenInclusion w p=a.z₀)
 (slope:∀i,a.P₀ a.z₀ i=fderiv ℝ w p (endUnitAxis i))
 (radial:p 0=actualGraphFaceRadialCoordinate a.k t d)(small:p 0≤1)
 (mp:0<margin)(floor:margin≤stationaryGraphPressure (c30rTod6FinitePhysicalRegularSharpFamily Q a.X a.μ a.ν a.s₀) a.P₀ a.z₀)
 (factor:(c30rGlobalL Q a.s₀ (a.X (c30rTod6PhysicalNullRelabel a.μ a.ν a.z₀)))^(1/3:ℝ)≤price):
 let Z:=c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (a.velocity a.z₀)
 |c30rTod6OriginalRimObserverLapse Q a.last|≤((price/Real.sqrt margin)*(|a.k| * (1+C)+(3*C)*‖Z‖)*(Real.exp (|a.k| * B))^α)*d^α:=by
 intro Z
 let f:=c30rTod6TheFootInTheActualFiniteGraphRoom p
 have posA:0<c30rTod6PhysicalNullRelabel a.μ a.ν (actualStationaryGraphWrittenInclusion w p) 0:=by rw [hg];exact a.armA
 have posB:0<c30rTod6PhysicalNullRelabel a.μ a.ν (actualStationaryGraphWrittenInclusion w p) 1:=by rw [hg];exact a.armB
 obtain ⟨rp,hi⟩:=c30rTod6_the_two_positive_physical_null_coordinates_of_the_genuine_graph_pay_its_height_bound_at_the_same_regular_radius a.μ a.ν μpos νpos w p posA posB
 have hF:=c30rTod6_the_true_finite_radial_foot_preserves_every_angular_reading_and_its_distance_is_the_actual_radial_slot p rp.le
 have deriv:=c30rTod6_the_same_signed_first_jet_gives_both_the_radial_derivative_and_the_full_operator_holder_price_at_its_own_angular_foot w p W α C cn rp.le pw footW Hc
 let oil:=(price/Real.sqrt margin)*(|a.k| * (1+C)+(3*C)*‖Z‖)*(Real.exp (|a.k| * B))^α
 have b:C30RTod6FirstHolderJetOnTheActualReflectedLimit a d α oil:=
   { w:=w,p:=p,foot:=f,t:=t,B:=B,Hc:=3*C,D:=C,M₀:=1,price:=price,margin:=margin,
     onGraph:=hg,Bnon:=bp,height:=ht,costnon:=mul_nonneg (by norm_num) cn,dnon:=cn,mnon:=zero_le_one,
     diff:=((wc.contDiffAt (W.isOpen.mem_nhds footW)).differentiableAt one_ne_zero),
     axis:=hF.1,trace:=Filter.Eventually.mono (show ∀ᶠ q in 𝓝 f,q∈W from W.isOpen.mem_nhds footW) (fun q hq=>zero q hq),
     mpos:=mp,factor:=factor,slope:=slope,lower:=floor,radial:=radial,small:=(radial ▸ small),
     distance:=hF.2.2.trans radial,size:=by simpa only [one_mul,←radial] using hi,
     radialDerivative:=deriv.1,holder:=by simpa only [←radial] using deriv.2,
     uniformPrice:=by simp only [one_mul,Z,oil,le_refl] }
 exact c30rTod6_the_same_joint_tilted_extraction_uses_its_actual_reflected_limiting_first_jet_to_bound_its_true_base_observation a d α oil dn ap al b

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_extracted_finite_observer_has_an_explicit_base_lapse_from_only_the_three_reflected_slope_prices_and_the_two_original_null_rulers
