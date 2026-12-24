import C30RTod6TheTrueNormalizedErnstFactorAndAllSixteenSharpSlotsVaryContinuouslyOnTheSameRecedingPhysicalFiniteCut
import C30RTod6TheActualStationaryGeneratorInTheRegularFiniteComparisonCoordinatesIsThePhysicalBoostAndItsOwnAngularAction
import TOD4_GRAPH_ACTUAL_TILTED_SAME_LAPSE_LIMIT

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform Tod3.Recovery
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}

def c30rTod6FinitePhysicalRegularSharpFamily (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ):Cov2:=
 c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s))

/-- This is the actual scalar on the original manifold, not input by name. -/
def c30rTod6ActualPhysicalBaseLapseOfItsTiltedRegularGraph
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ)(z:E)(P:GraphSlopeField):ℝ:=
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let y:=X (F z)
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let n:=((c30rGlobalL Q s y)^(-(1/3):ℝ)) • (J (stationaryGraphNormalCoord G P z))
 Neg.neg (c30rGlobalBaseTensor Q s y n (H.T y))

theorem c30rTod6_the_actual_regular_sharp_family_is_symmetric
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ)(z:E):
 (c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s z).transpose=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s z:=by
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let y:=X (F z)
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 have pair(i j:Ix4):G z i j=c30rGlobalSharpTensor Q s y (J (eAxis i)) (J (eAxis j)):=by
   let B:=c30rGlobalSharpTensor Q s
   have eq:chartB (c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X B)) z (eAxis i) (eAxis j)=B y (J (eAxis i)) (J (eAxis j)):=c30rTod6_the_true_regular_frame_reads_both_slots_of_the_physical_field_in_the_same_original_material_event B X μ ν z (eAxis i) (eAxis j)
   rw [chartB_axes] at eq
   exact eq

 ext i j
 change G z j i=G z i j
 calc
  G z j i=c30rGlobalSharpTensor Q s y (J (eAxis j)) (J (eAxis i)):=pair j i
  _=c30rGlobalSharpTensor Q s y (J (eAxis i)) (J (eAxis j)):=by
    simp only [c30rGlobalSharpEval]
    rw [actualMetric_symmetry H.g H.lorentz y (J (eAxis j)) (J (eAxis i))]
    ring
  _=G z i j:=(pair i j).symm

private theorem tod6_the_physical_base_lapse_is_the_same_sharp_scalar_on_each_actual_tilted_positive_slice
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ)(z K:E)(P:GraphSlopeField):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 0<c30rGlobalL Q s (X (F z))→mfderiv STModel STModel X (F z) (F K)=H.T (X (F z))→
 IsUnit (G z).det→0<stationaryGraphPressure G P z→
 c30rTod6ActualPhysicalBaseLapseOfItsTiltedRegularGraph Q X μ ν s z P =
 (c30rGlobalL Q s (X (F z)))^(1/3:ℝ)*(-chartB G z (stationaryGraphNormalCoord G P z) K):=by
 intro F G pos motion det pr
 simpa only [c30rTod6ActualPhysicalBaseLapseOfItsTiltedRegularGraph,c30rTod6FinitePhysicalRegularSharpFamily,G,F] using (c30rTod6_the_actual_positive_regular_chart_of_the_same_sharp_graph_produces_a_true_physical_base_unit_normal_and_exact_stationary_lapse
  Q s μ ν X z K P pos motion (c30rTod6_the_actual_regular_sharp_family_is_symmetric Q X μ ν s z) det pr).2.2

theorem c30rTod6_a_true_positive_stationary_graph_pressure_already_forces_a_nonsingular_native_metric_at_its_event
 (G:Cov2)(P:GraphSlopeField)(z:E)(h:0<stationaryGraphPressure G P z):IsUnit (G z).det:=by
 by_contra no
 have zero:(G z)⁻¹=0:=Matrix.nonsing_inv_apply_not_isUnit (G z) no
 simp [stationaryGraphPressure,zero] at h

theorem c30rTod6_the_regular_angular_velocity_is_continuous_from_the_same_smooth_stationary_material_action
 (P:ℝ×Ω→Ω)(z:E)(ps:ContDiffAt ℝ ∞ P (0,(z 2,z 3))):
 ContinuousAt (fun w:E=>fderiv ℝ P (0,(w 2,w 3)) (1,0)) z:=by
 let x:E→ℝ×Ω:=fun w=>(0,(w 2,w 3))
 have cx:Continuous x:=continuous_const.prodMk ((axisRead 2).continuous.prodMk (axisRead 3).continuous)
 have f:ContinuousAt (fderiv ℝ P) (0,(z 2,z 3)):=ps.continuousAt_fderiv (by simp)
 exact (f.comp (f:=x) cx.continuousAt).clm_apply continuousAt_const

/-- Inverting at a genuine nonsingular limit is a theorem of the coefficient
convergence. The approximating matrices and the original slope evaluations
determine the pressure; the lapse will use these same inverse entries. -/
theorem c30rTod6_the_same_sixteen_true_graph_coefficients_and_three_moving_slopes_pay_the_inverse_and_pressure_limits
 (Gn:ℕ→Cov2)(G₀:Cov2)(P:ℕ→GraphSlopeField)(P₀:GraphSlopeField)(z:ℕ→E)(z₀:E)
 (unit:IsUnit (G₀ z₀).det)
 (coeff:∀i j:Ix4,Tendsto (fun n=>Gn n (z n) i j) atTop (𝓝 (G₀ z₀ i j)))
 (jet:∀i,Tendsto (fun n=>P n (z n) i) atTop (𝓝 (P₀ z₀ i))):
 (∀i j:Ix4,Tendsto (fun n=>(Gn n (z n))⁻¹ i j) atTop (𝓝 ((G₀ z₀)⁻¹ i j))) ∧
 Tendsto (fun n=>stationaryGraphPressure (Gn n) (P n) (z n)) atTop (𝓝 (stationaryGraphPressure G₀ P₀ z₀)):=by
 let A:=fun n=>Gn n (z n)
 let A₀:=G₀ z₀
 have mat:Tendsto A atTop (𝓝 A₀):=tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (coeff i))
 have ir:(Ring.inverse:ℝ→ℝ)=Inv.inv:=funext (fun t=>Ring.inverse_eq_inv t)
 have inv:Tendsto (fun n=>(A n)⁻¹) atTop (𝓝 A₀⁻¹):=
   (continuousAt_matrix_inv A₀ (by rw [ir];exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp unit))).tendsto.comp mat
 have I(i j:Ix4):Tendsto (fun n=>(A n)⁻¹ i j) atTop (𝓝 (A₀⁻¹ i j)):=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inv i) j
 refine ⟨I,?_⟩
 unfold stationaryGraphPressure
 have t:=tendsto_finsetSum (Finset.univ:Finset Ix3) (fun i _=>(I 0 i.succ).mul (jet i))
 have u:=tendsto_finsetSum (Finset.univ:Finset Ix3) (fun i _=>tendsto_finsetSum (Finset.univ:Finset Ix3) (fun j _=>((I i.succ j.succ).mul (jet i)).mul (jet j)))
 simpa only [zero_sub,A,A₀] using ((((I 0 0).neg).add ((tendsto_const_nhds (x:=(2:ℝ))).mul t)).sub u)

private theorem tod6_a_true_regular_boost_is_continuous_from_its_angular_velocity
 (k:ℝ)(v:E→Ω)(q:E)(vc:ContinuousAt v q):
 ContinuousAt (fun w:E=>c30rTod6TrueRegularBoostField k (v w) w) q:=by
 change ContinuousAt (fun w:E=>(k*w 1) • eAxis 0 + (k*w 0) • eAxis 1 + (v w).1 • eAxis 2 + (v w).2 • eAxis 3) q
 have c₀:ContinuousAt (fun w:E=>(k*w 1) • eAxis 0) q:=(continuousAt_const.mul (axisRead 1).continuous.continuousAt).smul continuousAt_const
 have c₁:ContinuousAt (fun w:E=>(k*w 0) • eAxis 1) q:=(continuousAt_const.mul (axisRead 0).continuous.continuousAt).smul continuousAt_const
 have c₂:ContinuousAt (fun w:E=>(v w).1 • eAxis 2) q:=vc.fst.smul continuousAt_const
 have c₃:ContinuousAt (fun w:E=>(v w).2 • eAxis 3) q:=vc.snd.smul continuousAt_const
 exact ((c₀.add c₁).add c₂).add c₃

private theorem tod6_componentwise_true_metric_and_true_slope_limits_identify_the_coordinate_lapse_and_eventual_pressure
 (G:ℕ→Cov2)(G₀:Cov2)(P:ℕ→GraphSlopeField)(P₀:GraphSlopeField)(z:ℕ→E)(z₀:E)(K:E→E)
 (zp:Tendsto z atTop (𝓝 z₀))(Kc:ContinuousAt K z₀)
 (coeff:∀i j:Ix4,Tendsto (fun n=>G n (z n) i j) atTop (𝓝 (G₀ z₀ i j)))
 (jet:∀i,Tendsto (fun n=>P n (z n) i) atTop (𝓝 (P₀ z₀ i)))
 (unit:IsUnit (G₀ z₀).det)(spacelike:0<stationaryGraphPressure G₀ P₀ z₀):
 (∀ᶠ n in atTop,0<stationaryGraphPressure (G n) (P n) (z n)) ∧
 Tendsto (fun n=>-chartB (G n) (z n) (stationaryGraphNormalCoord (G n) (P n) (z n)) (K (z n)))
   atTop (𝓝 (-chartB G₀ z₀ (stationaryGraphNormalCoord G₀ P₀ z₀) (K z₀))) := by
 obtain ⟨I,pr⟩:=c30rTod6_the_same_sixteen_true_graph_coefficients_and_three_moving_slopes_pay_the_inverse_and_pressure_limits G G₀ P P₀ z z₀ unit coeff jet
 let c:=stationaryGraphPressure G₀ P₀ z₀/2
 have cp:0<c:=half_pos spacelike
 have ep:∀ᶠ n in atTop,c<stationaryGraphPressure (G n) (P n) (z n):=
   pr.eventually (Ioi_mem_nhds (show c<stationaryGraphPressure G₀ P₀ z₀ from half_lt_self spacelike))
 obtain ⟨_,_,normal⟩:=actualGraph_same_tilted_inverse_and_slope_preserve_pressure_and_normal
    G G₀ P P₀ z z₀ I jet c cp (ep.mono (fun n h=>le_of_lt h))
 have gen(i:Ix4):Tendsto (fun n=>K (z n) i) atTop (𝓝 (K z₀ i)):=(axisRead i).continuous.continuousAt.tendsto.comp (Kc.tendsto.comp zp)
 refine ⟨ep.mono (fun _ h=>cp.trans h),?_⟩
 exact actualGraph_tilted_same_physical_lapse_pairing_limit
   G G₀ z z₀ (fun n=>stationaryGraphNormalCoord (G n) (P n) (z n)) (fun n=>K (z n))
   (stationaryGraphNormalCoord G₀ P₀ z₀) (K z₀) coeff normal gen

private theorem tod6_multiply_an_actual_lapse_limit_in_its_own_units
 (n a b:ℕ→ℝ)(L x y:ℝ)(ah:Tendsto a atTop (𝓝 x))(bh:Tendsto b atTop (𝓝 y))
 (e:∀ᶠ j in atTop,n j=a j*b j)(e₀:L=x*y):Tendsto n atTop (𝓝 L):=by
 rw [e₀]
 exact (ah.mul bh).congr' (e.mono (fun _ h=>h.symm))

private theorem tod6_joint_scalar_limit_along_two_true_presentations
 {D:Type*}[TopologicalSpace D](a:ℝ×D→ℝ)(s:ℕ→ℝ)(s₀:ℝ)(y:ℕ→D)(y₀:D)
 (sc:Tendsto s atTop (𝓝 s₀))(yc:Tendsto y atTop (𝓝 y₀))(ac:ContinuousAt a (s₀,y₀)):
 Tendsto (fun j=>a (s j,y j)) atTop (𝓝 (a (s₀,y₀))):=ac.tendsto.comp (sc.prodMk_nhds yc)

private theorem tod6_the_positive_base_lapse_limit_from_a_single_regular_presentation
 (G:ℝ→Cov2)(K:E→E)(A:ℝ→E→ℝ)(L:ℝ→E→GraphSlopeField→ℝ)(good:ℝ→E→Prop)
 (s:ℕ→ℝ)(s₀:ℝ)(z:ℕ→E)(z₀:E)(P:ℕ→GraphSlopeField)(P₀:GraphSlopeField)
 (h₀:good s₀ z₀)(gr:∀ᶠ n in atTop,good (s n) (z n))
 (scalar:Tendsto (fun n=>A (s n) (z n)) atTop (𝓝 (A s₀ z₀)))
 (zc:Tendsto z atTop (𝓝 z₀))(kc:ContinuousAt K z₀)
 (coeff:∀i j:Ix4,Tendsto (fun n=>G (s n) (z n) i j) atTop (𝓝 (G s₀ z₀ i j)))
 (jet:∀i,Tendsto (fun n=>P n (z n) i) atTop (𝓝 (P₀ z₀ i)))
 (sl:0<stationaryGraphPressure (G s₀) P₀ z₀)
 (exactRead:∀t w R,good t w→IsUnit (G t w).det→0<stationaryGraphPressure (G t) R w→
    L t w R=A t w*(-chartB (G t) w (stationaryGraphNormalCoord (G t) R w) (K w))):
 Tendsto (fun n=>L (s n) (z n) (P n)) atTop (𝓝 (L s₀ z₀ P₀)):=by
 have unit:=c30rTod6_a_true_positive_stationary_graph_pressure_already_forces_a_nonsingular_native_metric_at_its_event (G s₀) P₀ z₀ sl
 obtain ⟨ep,pair⟩:=tod6_componentwise_true_metric_and_true_slope_limits_identify_the_coordinate_lapse_and_eventual_pressure
   (fun n=>G (s n)) (G s₀) P P₀ z z₀ K zc kc coeff jet unit sl
 let b(n:ℕ):ℝ:=-chartB (G (s n)) (z n) (stationaryGraphNormalCoord (G (s n)) (P n) (z n)) (K (z n))
 let b₀:ℝ:=-chartB (G s₀) z₀ (stationaryGraphNormalCoord (G s₀) P₀ z₀) (K z₀)
 apply tod6_multiply_an_actual_lapse_limit_in_its_own_units (fun n=>L (s n) (z n) (P n)) (fun n=>A (s n) (z n)) b (L s₀ z₀ P₀) (A s₀ z₀) b₀ scalar pair
 · filter_upwards [gr,ep] with n hg hp
   exact exactRead (s n) (z n) (P n) hg
     (c30rTod6_a_true_positive_stationary_graph_pressure_already_forces_a_nonsingular_native_metric_at_its_event (G (s n)) (P n) (z n) hp) hp
 · exact exactRead s₀ z₀ P₀ h₀ unit sl

set_option maxHeartbeats 1000000 in
set_option diagnostics true in
/-- No independent inverse, positive pressure in the approximants, limiting normal,
limiting lapse, or zero limiting slope is supplied.  The first graph jet,
positive radius, and the true smooth receiving metric and boosts determine
the limiting physical base lapse, including at a nonzero limiting slope. -/
theorem c30rTod6_the_actual_comparison_base_lapse_along_receding_counted_finite_cuts_converges_to_the_same_physical_unit_lapse_at_any_spacelike_tilted_first_jet
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν k:ℝ)(g:ℝ→Cov2)(O:Set E)(v:E→Ω)
 (s:ℕ→ℝ)(s₀:ℝ)(z:ℕ→E)(z₀:E)(P:ℕ→GraphSlopeField)(P₀:GraphSlopeField)
 (sc:Tendsto s atTop (𝓝 s₀))(zc:Tendsto z atTop (𝓝 z₀))(vc:ContinuousAt v z₀)
 (jet:∀i,Tendsto (fun n=>P n (z n) i) atTop (𝓝 (P₀ z₀ i)))
 (os:IsOpen O)(hs:s₀∈Icc (0:ℝ) 1)(sn:∀ᶠ n in atTop,s n∈Icc (0:ℝ) 1)
 (smooth:∀u∈Icc (0:ℝ) 1,∀w∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 i j) (u,w))
 (phys:∀u∈Icc (0:ℝ) 1,∀w∈O,0<w 0→0<w 1→g u w=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u) w):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν
 let K:=fun w:E=>c30rTod6TrueRegularBoostField k (v w) w
 F z₀∈O→0<F z₀ 0→0<F z₀ 1→ContinuousAt X (F z₀)→X (F z₀)∈H.outside→
 (∀w,F w∈O→0<F w 0→0<F w 1→mfderiv STModel STModel X (F w) (F (K w))=H.T (X (F w)))→
 (∀u∈Icc (0:ℝ) 1,∀w∈O,0<w 0→0<w 1→0<c30rGlobalL Q u (X w))→
 0<stationaryGraphPressure (G s₀) P₀ z₀→
 Tendsto (fun n=>c30rTod6ActualPhysicalBaseLapseOfItsTiltedRegularGraph Q X μ ν (s n) (z n) (P n)) atTop
 (𝓝 (c30rTod6ActualPhysicalBaseLapseOfItsTiltedRegularGraph Q X μ ν s₀ z₀ P₀)):=by
 intro F G K zo a b xreg doc action good spacelike
 let admissible:=fun (t:ℝ)(w:E)=>t∈Icc (0:ℝ) 1 ∧ F w∈O ∧ 0<F w 0 ∧ 0<F w 1
 let Φ:ℝ×M→ℝ:=fun p=>(c30rGlobalL Q p.1 p.2)^(1/3:ℝ)
 let money:=fun (t:ℝ)(w:E)=>Φ (t,X (F w))
 let obs:=c30rTod6ActualPhysicalBaseLapseOfItsTiltedRegularGraph Q X μ ν
 have fv:Tendsto (fun n=>F (z n)) atTop (𝓝 (F z₀)):=F.continuous.continuousAt.tendsto.comp zc
 have valid:∀ᶠ n in atTop,admissible (s n) (z n):=
   sn.and ((fv.eventually (os.mem_nhds zo)).and
     ((((axisRead 0).continuous.continuousAt.tendsto.comp fv).eventually (Ioi_mem_nhds a)).and
       (((axisRead 1).continuous.continuousAt.tendsto.comp fv).eventually (Ioi_mem_nhds b))))
 have yc:Tendsto (fun n=>X (F (z n))) atTop (𝓝 (X (F z₀))):=xreg.tendsto.comp fv
 have cc:ContinuousAt Φ (s₀,X (F z₀)):=
   c30rTod6_the_original_ADM_normalized_Ernst_cube_root_is_jointly_continuous_at_each_true_positive_finite_material_event
     Q s₀ hs (X (F z₀)) doc (good s₀ hs (F z₀) zo a b)
 have sca:Tendsto (fun n=>money (s n) (z n)) atTop (𝓝 (money s₀ z₀)):=
   tod6_joint_scalar_limit_along_two_true_presentations Φ s s₀ (fun n=>X (F (z n))) (X (F z₀)) sc yc cc
 have coeff(i j:Ix4):Tendsto (fun n=>G (s n) (z n) i j) atTop (𝓝 (G s₀ z₀ i j)):=by
   simpa only [G,c30rTod6FinitePhysicalRegularSharpFamily] using
     c30rTod6_moving_positive_cut_samples_converge_in_all_sixteen_true_sharp_slots_from_the_one_original_signed_material_family
       Q X μ ν g O s s₀ z z₀ sc zc os hs sn smooth phys zo a b i j
 have kc:ContinuousAt K z₀:=tod6_a_true_regular_boost_is_continuous_from_its_angular_velocity k v z₀ vc
 apply tod6_the_positive_base_lapse_limit_from_a_single_regular_presentation G K money obs admissible s s₀ z z₀ P P₀
   ⟨hs,zo,a,b⟩ valid sca zc kc coeff jet spacelike
 intro t w p hw hu hp
 have hv:0<c30rGlobalL Q t (X (F w)):=good t hw.1 (F w) hw.2.1 hw.2.2.1 hw.2.2.2
 have ht:mfderiv STModel STModel X (F w) (F (K w))=H.T (X (F w)):=action w hw.2.1 hw.2.2.1 hw.2.2.2
 exact tod6_the_physical_base_lapse_is_the_same_sharp_scalar_on_each_actual_tilted_positive_slice Q X μ ν t w (K w) p hv ht hu hp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_comparison_base_lapse_along_receding_counted_finite_cuts_converges_to_the_same_physical_unit_lapse_at_any_spacelike_tilted_first_jet
