import C30RTod6EveryOriginalUncutCompactADMGraphGeneratesItsActualOpenRegraphAndFutureMaximalObserverInTheReceivingFrameWithoutAnotherOldLorentzCoframeOrSpatialInverse
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]

private theorem timelikeGraphFiberRolle6 (h:V→ℝ)(O:Opens V)(c v:ℝ→E)(l r:ℝ)(lr:l<r)
 (cc:ContinuousOn c (Icc l r))(dc:∀t∈Ioo l r,HasDerivAt c (v t) t)(hs:ContDiffOn ℝ ∞ h O)
 (inside:∀t∈Icc l r,(actualAxisRepack (c t)).2∈O)
 (no:∀t∈Ioo l r,(actualAxisRepack (v t)).1≠fderiv ℝ h (actualAxisRepack (c t)).2 (actualAxisRepack (v t)).2):
 (actualAxisRepack (c l)).1=h (actualAxisRepack (c l)).2 →
 (actualAxisRepack (c r)).1≠h (actualAxisRepack (c r)).2:=by
 let τ:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
 let π:E→L[ℝ]V:=(ContinuousLinearMap.snd ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
 let φ:=fun t=>τ (c t)-h (π (c t))
 let dp:=fun t=>τ (v t)-fderiv ℝ h (π (c t)) (π (v t))
 have pc:ContinuousOn φ (Icc l r):=(τ.continuous.comp_continuousOn cc).sub (hs.continuousOn.comp (π.continuous.comp_continuousOn cc) inside)
 have deriv(t:ℝ)(ht:t∈Ioo l r):HasDerivAt φ (dp t) t:=by
   have hi:π (c t)∈O:=inside t ⟨ht.1.le,ht.2.le⟩
   have hh:DifferentiableAt ℝ h (π (c t)):=(hs.contDiffAt (O.isOpen.mem_nhds hi)).differentiableAt (by simp)
   exact (τ.hasFDerivAt.comp_hasDerivAt t (dc t ht)).sub
     (hh.hasFDerivAt.comp_hasDerivAt t (π.hasFDerivAt.comp_hasDerivAt t (dc t ht)))
 intro left right
 have eq:φ l=φ r:=by
   change (actualAxisRepack (c l)).1-h (actualAxisRepack (c l)).2=(actualAxisRepack (c r)).1-h (actualAxisRepack (c r)).2
   rw [left,right,sub_self,sub_self]
 obtain ⟨t,ht,van⟩:=exists_hasDerivAt_eq_zero lr pc eq deriv
 exact no t ht (sub_eq_zero.mp van)

/-- The compact physical solution supplies its own no-double-crossing law
for each genuine timelike fibre in an uncut native chart. No chronology
or global achronality of the compact artificial filling is postulated.
Its stationarity transfers the measured positive graph tangent Gram to
every height of the same vertical slab before applying Rolle. -/
theorem c30rTod6_the_same_real_compact_ADM_maximal_graph_cannot_be_met_twice_by_an_actual_timelike_segment_in_its_uncut_native_stationary_room
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(p:T)(u:T→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
 (O:Opens V)(inside:(O:Set V)⊆(A.chart p).target)
 (lor:∀y∈O,∃L:E≃L[ℝ]E,∀v b,chartB (D.metricAt s p) (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b))
 (c v:ℝ→E)(l r:ℝ)(lr:l<r)(cc:ContinuousOn c (Icc l r))(dc:∀t∈Ioo l r,HasDerivAt c (v t) t)
 (stay:∀t∈Icc l r,(actualAxisRepack (c t)).2∈O)
 (time:∀t∈Ioo l r,chartB (D.metricAt s p) (c t) (v t) (v t)<0):
 let h:V→ℝ:=u∘(A.chart p).symm
 (actualAxisRepack (c l)).1=h (actualAxisRepack (c l)).2 →
 (actualAxisRepack (c r)).1≠h (actualAxisRepack (c r)).2:=by
 intro h
 let G:=D.metricAt s p
 let j:=actualGraphTiltedRepackImmersion h
 have gauge:=c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room A D s p u C P zero O inside G h (fun _ _=>rfl) (fun _ _ _=>rfl) lor
 apply timelikeGraphFiberRolle6 h O c v l r lr cc dc gauge.1 stay
 intro t ht bad
 let y:V:=(actualAxisRepack (c t)).2
 let b:V:=(actualAxisRepack (v t)).2
 have oy:y∈O:=stay t ⟨ht.1.le,ht.2.le⟩
 have dh:DifferentiableAt ℝ h y:=(gauge.1.contDiffAt (O.isOpen.mem_nhds oy)).differentiableAt (by simp)
 have leg:fderiv ℝ j y b=v t:=by
   rw [show fderiv ℝ j y b=actualAxisRepack.symm (fderiv ℝ h y b,b) from actualGraph_same_tilted_repack_immersion_true_differential h y b dh]
   apply actualAxisRepack.injective
   rw [actualAxisRepack.apply_symm_apply]
   exact Prod.ext bad.symm rfl
 have old(z:E)(hz:(actualAxisRepack z).2=y):G z=G (actualAxisRepack.symm (0,y)):=by
   simp only [G,ActualFillingNativeADMAtlas.metricAt,hz,ContinuousLinearEquiv.apply_symm_apply]
 have sa:G (j y)=G (actualAxisRepack.symm (0,y)):=old _ (by simp only [j,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply])
 have line:G (c t)=G (j y):=(old _ rfl).trans sa.symm
 have neg:chartB G (j y) (v t) (v t)<0:=by
   have a:chartB G (c t) (v t) (v t)=chartB G (j y) (v t) (v t):=by simp only [chartB_eval,line]
   rw [←a];exact time t ht
 obtain ⟨L,lb⟩:=lor y oy
 have fr(a b:E):chartB G (j y) a b=graphMinkowskiPair (L a) (L b):=by
   calc
     _=chartB G (actualAxisRepack.symm (0,y)) a b:=by simp only [chartB_eval,sa]
     _=_:=lb a b
 let m:=(stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘j) y
 obtain ⟨_,_,unit,_,orth,_⟩:=gauge.2.2 y oy
 have vt:v t≠0:=by intro vv;rw [vv] at neg;simpa using neg
 have tang:chartB G (j y) m (v t)=0:=by rw [←leg];exact orth b
 have pos:0<graphMinkowskiPair (L (v t)) (L (v t)):=actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L m) (L (v t))
   ((fr m m).symm.trans unit) ((fr m _).symm.trans tang) (fun n=>vt (L.injective (n.trans L.map_zero.symm)))
 rw [fr] at neg
 exact (not_lt_of_ge (le_of_lt pos)) neg

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_real_compact_ADM_maximal_graph_cannot_be_met_twice_by_an_actual_timelike_segment_in_its_uncut_native_stationary_room
