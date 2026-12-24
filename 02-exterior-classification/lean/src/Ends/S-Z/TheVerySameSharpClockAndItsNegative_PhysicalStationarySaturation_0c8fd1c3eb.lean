import C30RSeatEndsTheActualChosenPositiveGravityTerminalClockItselfHasUniformlyNegativeInverseSquareForEveryCanonicalSharpParameterOnTheWholePhysicalAngularRimR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][CompactSpace C]



/-- An estimate in the genuine clock-zero room is transported in the moving
four-dimensional coordinate frame. Both the co-vector and the tensor are
the original fields at the translated point, at the same deformation
parameter. This requires no bound on the norm of the flow differential. -/
theorem the_true_saturated_physical_rim_clock_and_the_canonical_sharp_metric_have_unchanged_actual_differentials_in_every_real_time_translate_of_its_native_chart
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 {U:Set (OrbitSpace H.flow H.outside)}{depth:OrbitSpace H.flow H.outside→ℝ}(uo:IsOpen U)(T:C30RTod5ActualDeepEndClock adm U depth)
 (X:E→M)(z:E)(reg:ContMDiffAt STModel STModel ∞ X z)
 (sat:X z∈c30rTod5ActualPhysicalSaturation adm U)(time s:ℝ):
 let Y:=H.flow.eval time∘X
 restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z ∧
 T.t (Y z)=time+T.t (X z) ∧ chartPartial (T.t∘Y) z=chartPartial (T.t∘X) z:=by
 intro Y
 have oo:=c30rTod5_actual_saturation_of_an_open_orbit_room_is_open adm uo
 have aff(w:E)(h:X w∈c30rTod5ActualPhysicalSaturation adm U):T.t (Y w)=time+T.t (X w):=by
   obtain ⟨p,hp,zp⟩:=h
   change (adm.product.symm p).2∈U at hp
   change T.t (H.flow.eval time (X w))=time+T.t (X w)
   rw [←zp];exact T.affine p hp time
 have out:X z∈H.outside:=by obtain ⟨p,_,eq⟩:=sat;exact eq ▸ p.property
 have matrix:restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z:=by
   funext k j
   change c30rGlobalSharpTensor Qe s (H.flow.eval time (X z)) (mfderiv STModel STModel ((H.flow.eval time)∘X) z (eAxis k)) (mfderiv STModel STModel ((H.flow.eval time)∘X) z (eAxis j))=_
   rw [mfderiv_comp z ((H.metric_stationary time).1.mdifferentiable (by simp) _) (reg.mdifferentiableAt (by simp))]
   exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Qe s time (X z) out _ _
 have T0:ContMDiffAt STModel RModel ∞ T.t (X z):=T.tS.contMDiffAt (oo.mem_nhds sat)
 have T1:ContDiffAt ℝ ∞ (T.t∘X) z:=contMDiffAt_iff_contDiffAt.mp (T0.comp z reg)
 have germ:T.t∘Y=ᶠ[𝓝 z] (fun w=>time+(T.t∘X) w):=by
   filter_upwards [reg.continuousAt.preimage_mem_nhds (oo.mem_nhds sat)] with w hw
   exact aff w hw
 have eq:HasFDerivAt (T.t∘Y) (fderiv ℝ (T.t∘X) z) z:=((T1.differentiableAt (by simp)).hasFDerivAt.const_add time).congr_of_eventuallyEq germ
 exact ⟨matrix,aff z sat,funext (fun k=>congrArg (fun f:E→L[ℝ]ℝ=>f (eAxis k)) eq.fderiv)⟩

/-- The orbit in this assertion is literally the one registered by the
actual cap, not a new orbit cut chosen from its limiting model. -/
theorem the_actual_time_zero_material_reading_puts_its_same_non_degenerate_angular_rim_and_each_of_its_points_in_the_open_saturation_of_the_original_deep_end_clock
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {I Y:Type*}[TopologicalSpace Y](C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)(i:I)
 (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y) C i)(write:ℝ→Y→M)
 (zero:∀s>W.cut,∀y,∃h:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,h⟩ ∧ W.time.t (write s y)=0):
 let O: Set (OrbitSpace H.flow H.outside):={q|q∈W.chart.source ∧ W.cut<(W.chart q).1}
 IsOpen O ∧ ∀r∈Ioo (0:ℝ) (Real.exp (-W.cut)),∀y,write (-Real.log r) y∈c30rTod5ActualPhysicalSaturation adm O ∧ W.time.t (write (-Real.log r) y)=0:=by
 intro O
 refine ⟨W.chart.continuousOn.fst.isOpen_inter_preimage W.chart.open_source isOpen_Ioi,?_⟩
 intro r hr y
 have L:Real.log r< -W.cut:=by simpa only [Real.log_exp] using Real.log_lt_log hr.1 hr.2
 have B:W.cut< -Real.log r:=by linarith
 obtain ⟨h,receipt,t⟩:=zero _ B y
 let w:H.actualOutsideOpen:=⟨write (-Real.log r) y,h⟩
 have orb:H.actualOrbitProjection w=(adm.product.symm w).2:=by
   have eq:=adm.orbit (adm.product.symm w).1 (adm.product.symm w).2
   rwa [Prod.mk.eta,adm.product.apply_symm_apply] at eq
 have rt:(-Real.log r,y)∈W.chart.target:=by rw [W.target];exact ⟨W.deep.trans B,mem_univ _⟩
 have d:W.chart.symm (-Real.log r,y)∈O:=by
   refine ⟨W.chart.map_target rt,?_⟩
   change W.cut<(W.chart (W.chart.symm (-Real.log r,y))).1
   rw [W.chart.right_inv rt];exact B
 have o:(adm.product.symm w).2∈O:=((show W.chart.symm (-Real.log r,y)=H.actualOrbitProjection w from receipt).trans orb) ▸ d
 exact ⟨⟨w,o,rfl⟩,t⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_saturated_physical_rim_clock_and_the_canonical_sharp_metric_have_unchanged_actual_differentials_in_every_real_time_translate_of_its_native_chart
#print axioms EMClassification.C30RSeatEnds.the_actual_time_zero_material_reading_puts_its_same_non_degenerate_angular_rim_and_each_of_its_points_in_the_open_saturation_of_the_original_deep_end_clock
