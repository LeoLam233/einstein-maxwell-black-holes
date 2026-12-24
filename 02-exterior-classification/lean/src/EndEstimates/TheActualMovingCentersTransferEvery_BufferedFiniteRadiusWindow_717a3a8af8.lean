import C30RTod6OneActualMaximalFillingHasItsSameGeometricZeroGaugeAndTrueFutureNormalAtEveryRecenteredPositiveGravityAnnularPointWithoutAnotherMaximalityInput
import C30RTod6TheSingleOriginalCompactBookOfEntirePositiveGravityAnglesPaysAllRecentredPhysicalRectanglesOnEveryBufferedNormalizedAnnulusAtOnceWithoutAnyChartOrScaleOwnershipAssumption

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

private def actualAnnularAxisUnits (r:ℝ)(i:Ix4):ℝ:=if i=0 then r else 1

private theorem trueAnnularReverseClockRow (r:ℝ)(rp:0<r)(old new:Matrix Ix4 Ix4 ℝ)
 (good:IsUnit new.det)
 (slot:∀i j,old i j=actualAnnularAxisUnits r i*new i j*actualAnnularAxisUnits r j):
 old⁻¹ 0 0=r⁻¹^2*new⁻¹ 0 0:=by
 classical
 let D:=Matrix.diagonal (actualAnnularAxisUnits r)
 let U:=Matrix.diagonal (actualAnnularAxisUnits r⁻¹)
 have cancel:D*U=1:=by
   rw [Matrix.diagonal_mul_diagonal]
   have a:(actualAnnularAxisUnits r)*(actualAnnularAxisUnits r⁻¹)=1:=by
     funext i;by_cases iz:i=0 <;> simp [actualAnnularAxisUnits,iz,rp.ne']
   change Matrix.diagonal (actualAnnularAxisUnits r * actualAnnularAxisUnits r⁻¹) = 1
   rw [a]
   change Matrix.diagonal (fun _ : Ix4 => (1:ℝ)) = 1
   exact Matrix.diagonal_one
 have matrix:old=D*new*D:=by
   ext i j;rw [Matrix.mul_diagonal,Matrix.diagonal_mul,slot]
 have product:old*(U*new⁻¹*U)=1:=by
   rw [matrix]
   calc (D*new*D)*(U*new⁻¹*U)=D*(new*(D*U)*new⁻¹)*U:=by simp only [Matrix.mul_assoc]
        _=1:=by rw [cancel,Matrix.mul_one,Matrix.mul_nonsing_inv new good,Matrix.mul_one,cancel]
 have inv:old⁻¹=U*new⁻¹*U:=Matrix.inv_eq_right_inv product
 rw [inv,Matrix.mul_diagonal,Matrix.diagonal_mul]
 simp [actualAnnularAxisUnits];ring

/-- Undo the genuine affine Rindler re-centering on the original metric.
Both time floors on the moving boxes and their four-metric size give the
actual inverse clock, covariant clock and every coefficient on the unshifted
window, at *each height*, independently of any maximal graph or its normal. -/
theorem c30rTod6_on_a_true_positive_buffered_radial_interval_all_original_heights_have_actual_time_and_inverse_time_floors_and_bounded_physical_coefficients_from_their_same_recentered_metric_values
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(h:MetricField M)(μ ν κ ε:ℝ)(a:Ω)(x:V)(t lo hi τ A:ℝ)
 (lp:0<lo)(rx:lo≤x 0)(xr:x 0≤hi)(tp:0<τ)(ap:0≤A):
 let r:=x 0;let b:Ω:=(x 1,x 2)
 let g:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε a
 let G:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ (ε*r) (a+ε • b)
 let z:=actualAxisRepack.symm (t,x);let w:=actualAxisRepack.symm (t,endUnitAxis 0)
 IsUnit (G w).det→G w 0 0≤ -τ→(G w)⁻¹ 0 0≤ -τ→(∀i j,|G w i j|≤A)→
 τ/hi^2≤graphActualClockSquare g (axisRead 0) z ∧ lo^2*τ≤ -g z 0 0 ∧
   ∀i j,|g z i j|≤(max 1 hi)^2*A:=by
 intro r b g G z w det tim inv Gsize
 have rp:0<r:=lp.trans_le rx
 have hip:0<hi:=rp.trans_le xr
 let u:V→ℝ:=fun _=>t
 let S₁:=c30rTod6TrueRindlerSpatialRecenter r b
 have center:S₁ (endUnitAxis 0)=x:=by
   apply PiLp.ext;intro i;fin_cases i <;> simp [S₁,r,b,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 have cm:=c30rTod6_the_two_physical_maximal_graph_writers_of_a_finite_recentering_are_literally_the_same_immersion_composed_with_its_nonsingular_spatial_reader r rp b u
 have zz:=congrFun cm.1 (endUnitAxis 0)
 change c30rTod6TrueRindlerAffineRecenter r b w = actualAxisRepack.symm (t,S₁ (endUnitAxis 0)) at zz
 rw [center] at zz
 have slots(i j:Ix4):g z i j=actualAnnularAxisUnits r i*G w i j*actualAnnularAxisUnits r j:=by
   have val:=c30rTod6_recentring_the_true_finite_angular_and_radial_observer_uses_the_same_original_tensor_and_only_the_explicit_conformal_and_spatial_ruler_factors X h μ ν κ ε r a b w i j
   change G w i j=r⁻¹^2*c30rTod6TrueRindlerRecenterSlot r i*c30rTod6TrueRindlerRecenterSlot r j*g (c30rTod6TrueRindlerAffineRecenter r b w) i j at val
   rw [zz] at val
   rw [val]
   by_cases iz:i=0 <;> by_cases jz:j=0 <;> simp only [actualAnnularAxisUnits,c30rTod6TrueRindlerRecenterSlot,iz,jz,if_true,if_false] <;> field_simp [rp.ne'] <;> ring
 have i00:=trueAnnularReverseClockRow r rp (g z) (G w) det slots
 have iEq:(-(g z)⁻¹ 0 0)*r^2= -(G w)⁻¹ 0 0:=by
   rw [i00];field_simp [rp.ne']
 have low:τ≤ -(G w)⁻¹ 0 0:=by linarith only [inv]
 have non:0≤ -(g z)⁻¹ 0 0:=by
   rw [i00,neg_mul_eq_mul_neg]
   exact mul_nonneg (sq_nonneg _) (tp.le.trans low)
 have small:r^2≤hi^2:=by simpa only [pow_two] using mul_self_le_mul_self rp.le xr
 have big:lo^2≤r^2:=by simpa only [pow_two] using mul_self_le_mul_self lp.le rx
 have clock:τ/hi^2≤ -(g z)⁻¹ 0 0:=(div_le_iff₀ (sq_pos_of_pos hip)).mpr
   ((low.trans_eq iEq.symm).trans (mul_le_mul_of_nonneg_left small non))
 have c00:g z 0 0=r^2*G w 0 0:=by rw [slots];simp [actualAnnularAxisUnits];ring
 have con:τ≤ -G w 0 0:=by linarith only [tim]
 have floor:lo^2*τ≤ -g z 0 0:=by
   rw [c00,neg_mul_eq_mul_neg]
   exact mul_le_mul big con tp.le (sq_nonneg r)
 refine ⟨?_,floor,?_⟩
 · rwa [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric]
 · intro i j
   have lim(k:Ix4):actualAnnularAxisUnits r k≤max 1 hi:=by by_cases kz:k=0 <;> simp only [actualAnnularAxisUnits,kz,if_true,if_false];exact xr.trans (le_max_right _ _);exact le_max_left _ _
   have nn(k:Ix4):0≤actualAnnularAxisUnits r k:=by by_cases kz:k=0 <;> simp [actualAnnularAxisUnits,kz,rp.le]
   rw [slots,abs_mul,abs_mul,abs_of_nonneg (nn i),abs_of_nonneg (nn j)]
   calc (actualAnnularAxisUnits r i*|G w i j|)*actualAnnularAxisUnits r j≤(max 1 hi*A)*(max 1 hi):=
          mul_le_mul (mul_le_mul (lim i) (Gsize i j) (abs_nonneg _) ((nn i).trans (lim i)))
             (lim j) (nn j) (mul_nonneg ((nn i).trans (lim i)) ap)
        _=_:=by ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_on_a_true_positive_buffered_radial_interval_all_original_heights_have_actual_time_and_inverse_time_floors_and_bounded_physical_coefficients_from_their_same_recentered_metric_values
