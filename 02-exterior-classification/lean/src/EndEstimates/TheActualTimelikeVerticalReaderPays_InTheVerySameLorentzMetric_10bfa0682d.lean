import C30RTod6TheObservedSlopeAndPressureOnARealMovingFiniteBoxProduceTheirOwnCommonCompactConvexJetRoomAndTheFourHolderPricesNearAnyPhysicalParameter

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem tod6_work_pair_in_the_actual_inverse_room (B:Matrix Ix4 Ix4 ℝ) (x y:E):
 actualFillingPair4 B x y = chartB (fun _=>B) 0 y x:=by
 rw [actualFillingPair4,chartB_eval]
 apply Finset.sum_congr rfl; intro i hi
 rw [Finset.sum_mul]
 apply Finset.sum_congr rfl;intro j hj;ring

/-- A covector annihilating the original timelike vertical line raises
to its Lorentz orthogonal space. This is the inverse screen used by the
true tilted comparison chamber, not a sign condition on coordinate slices. -/
theorem c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen
 (B:Matrix Ix4 Ix4 ℝ)(d:IsUnit B.det)
 (L:E≃L[ℝ]E)(lg:∀x y,actualFillingPair4 B x y=graphMinkowskiPair (L x) (L y))
 (time:B 0 0<0)(v:E)(v0:v 0=0):
 0≤chartB (fun _=>B⁻¹) 0 v v:=by
 classical
 let f:Ix4→ℝ:=fun i=>v i
 let w:E:=WithLp.toLp 2 (B⁻¹ *ᵥ f)
 have raised(i:Ix4):(∑j:Ix4,B i j*w j)=v i:=by
   change (B *ᵥ (B⁻¹ *ᵥ f)) i=f i
   rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv B d,Matrix.one_mulVec]
 have wTime:actualFillingPair4 B w (eAxis 0)=0:=by
   rw [actualFillingPair4];simp_rw [raised]
   change (∑i:Ix4,v i*(if i=0 then (1:ℝ) else 0))=0
   simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using v0
 have price:actualFillingPair4 B w w=chartB (fun _=>B⁻¹) 0 v v:=by
   rw [actualFillingPair4,chartB_eval];simp_rw [raised]
   apply Finset.sum_congr rfl;intro i hi
   change v i*(∑j:Ix4,B⁻¹ i j*v j)=_
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro j hj;ring
 let r:=Real.sqrt (-(B 0 0))
 have rp:0<r:=Real.sqrt_pos.mpr (neg_pos.mpr time)
 have r2:r^2= -(B 0 0):= Real.sq_sqrt (neg_nonneg.mpr time.le)
 let n:=r⁻¹ • eAxis 0
 have unit:graphMinkowskiPair (L n) (L n)= -1:=by
   rw [←lg,tod6_work_pair_in_the_actual_inverse_room]
   simp only [n,map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes]
   field_simp [rp.ne']; nlinarith only [r2]
 have sw(x y:E):graphMinkowskiPair x y=graphMinkowskiPair y x:=by
   unfold graphMinkowskiPair; simp only [mul_comm]
 have orth:graphMinkowskiPair (L n) (L w)=0:=by
   rw [sw,←lg,tod6_work_pair_in_the_actual_inverse_room]
   have e:chartB (fun _=>B) 0 (eAxis 0) w=0:=(tod6_work_pair_in_the_actual_inverse_room B w (eAxis 0)).symm.trans wTime
   simp only [n,map_smul,_root_.smul_apply,smul_eq_mul,e,mul_zero]
 rw [←price,lg]
 by_cases z:L w=0
 · simp [z,graphMinkowskiPair]
 · exact (actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L n) (L w) unit orth z).le

/-- The observed axis is timelike for this same physical metric.
No separate positivity of the inverse screen is needed. -/
theorem c30rTod6_the_true_timelike_vertical_finite_reader_and_the_observed_slopes_pay_the_four_local_prices_for_the_actual_maximal_fillings
 (G:ℝ→Cov2)(U:Set (ℝ×E))(openU:IsOpen U)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U)
 (gN:∀q∈U,(G q.1 q.2).det<0)(gSym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2)
 (gLor:∀q∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w))
 (c t:ℝ)(z:V)(event:(c,actualAxisRepack.symm (t,z))∈U)
 (vertical:G c (actualAxisRepack.symm (t,z)) 0 0<0)
 (m M:ℝ)(mp:0<m):
 ∃r>0,∀(s:ℕ→ℝ)(u:ℕ→V→ℝ)(R d:ℝ),0<R→R≤1→3*R<d→d≤r→
 (∀n,s n∈closedBall c r)→(∀n,ContDiffOn ℝ 1 (u n) (ball z d))→
 (∀n y,y∈ball z d→u n y∈closedBall t r ∧ ‖(actualGraphFullJetDisplay (u n) y).2.2‖≤M ∧ m≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) y))→
 (∀n (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫y,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
         (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0)→
 ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀n,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (u n) ∧
   ∀i:Ix3,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (chartDirectional (endUnitAxis i) (u n)):=by
 obtain ⟨L,hL⟩:=gLor _ event
 apply c30rTod6_one_original_tilted_comparison_box_uses_its_measured_pressure_and_slope_to_pay_its_four_uniform_holder_slots_on_a_genuine_nearby_physical_parameter_window G U openU gS gN gSym gLor c t z event _ m M mp
 exact c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen _ (isUnit_iff_ne_zero.mpr (gN _ event).ne) L hL vertical

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_timelike_vertical_finite_reader_and_the_observed_slopes_pay_the_four_local_prices_for_the_actual_maximal_fillings
