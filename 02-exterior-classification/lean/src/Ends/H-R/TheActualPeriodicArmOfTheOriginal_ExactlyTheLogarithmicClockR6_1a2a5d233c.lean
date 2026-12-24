import C30RSeatEndsEachOriginalPeriodicGaussianHalfAtAMissingBifurcationOriginReadsTheTrueEinsteinMaxwellFieldsAtEverySignedRadiusForAllPhysicalLogarithmicTimesR7
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

theorem original_tensor_in_one_written_ambient_room_equals_its_literal_physical_pullback_in_every_pair_of_source_vectors
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (B:MetricField M)(p:M)(X:E→M)(x:E)(sm:ContMDiffAt 𝓘(ℝ,E) STModel ∞ X x)
    (sx:X x∈(extChartAt STModel p).source)(u v:E):
    PhysicalPullbackAt B X x u v=immersionMetric (coordTensor B p) ((extChartAt STModel p)∘X) x u v:=by
  let e:=extChartAt STModel p;let j:=e∘X
  have ey:j x∈e.target:=e.map_source sx
  have we:ContMDiffAt STModel STModel ∞ e (X x):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using sx)
  have smooth:ContDiffAt ℝ ∞ j x:=contMDiffAt_iff_contDiffAt.mp (we.comp x sm)
  have back:MDifferentiableAt STModel STModel e.symm (j x):=((contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ey)).mdifferentiableAt (by decide)
  have same:X=ᶠ[𝓝 x](e.symm∘j):=(sm.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds sx)).mono (fun z hz=>(e.left_inv hz).symm)
  have D:=((back.hasMFDerivAt.comp x (smooth.differentiableAt (by decide)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq same).mfderiv
  change B (X x) (mfderiv 𝓘(ℝ,E) STModel X x u) (mfderiv 𝓘(ℝ,E) STModel X x v)=chartB (coordTensor B p) (j x) (fderiv ℝ j x u) (fderiv ℝ j x v)
  rw [chartB_physical]
  have c:e.symm (j x)=X x:=e.left_inv sx
  rw [c,D];rfl

/-- At each real center (0,t,l) the original exponential furnishes an
actual *open* four-dimensional Gaussian row. A single angular chart at l
is kept throughout. Compactness is used only on [0,T]; the period moves
the equality of actual tensors to all times, without extending an
arbitrarily fixed spacetime coordinate chart over the whole orbit. -/
theorem the_actual_normal_column_of_one_true_signed_periodic_Gaussian_half_equals_the_original_clock_on_a_fixed_radial_and_angular_neighborhood_at_all_real_times
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T s:ℝ)(tp:0<T)
    (rooms:∀t y,ActualRegularLogGaussianPrice H V J κ t y)
    (y:C):
    let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ));let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
    ∀O:Set (ℝ×ℝ),IsOpen O→e y∈O→O⊆e.target→∀η:ℝ,0<η→
    (∀r∈Ioo (-η) η,∀b∈O,∀t:ℝ,PhysicalRegularAt X (r,t,b) ∧ X (r,t+T,b)=H.flow.eval s (X (r,t,b)) ∧
       ∀u v:E,PhysicalPullbackAt H.g X (r,t+T,b) u v=PhysicalPullbackAt H.g X (r,t,b) u v ∧
           PhysicalPullbackAt H.F X (r,t+T,b) u v=PhysicalPullbackAt H.F X (r,t,b) u v)→
    ∃O':Set (ℝ×ℝ),IsOpen O' ∧ e y∈O' ∧ O'⊆O ∧ ∃δ>0,δ≤η ∧
      PhysicalPeriodicEinsteinMaxwellGaussianTube H X T s δ O' ∧
      ∀r∈Ioo (-δ) δ,∀b∈O',∀t:ℝ,∀v:E,PhysicalPullbackAt H.g X (r,t,b) v (1,0)=v.2.1:=by
  intro e E X O oo oy oin η ep big
  let b₀:ℝ×(ℝ×ℝ):=(0,e y)
  let Φ:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>(z.2.1,z.1,z.2.2)
  let D:=Ioo (-η) η ×ˢ O
  let Good:Set (ℝ×(ℝ×(ℝ×ℝ))):={z | ∀v:E,PhysicalPullbackAt H.g X (Φ z) v (1,0)=v.2.1}
  have sw:Continuous Φ:=(continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have at0:b₀∈D:=⟨⟨neg_lt_zero.mpr ep,ep⟩,oy⟩
  have near(t:ℝ):(t,b₀)∈interior Good:=by
    obtain ⟨A,U,uo,ux,_,_,gauge⟩:=(rooms t y).1
    apply mem_interior_iff_mem_nhds.mpr
    have pre:=sw.continuousAt (x:=(t,b₀)) |>.preimage_mem_nhds (uo.mem_nhds ux)
    filter_upwards [pre] with z hz
    intro v
    obtain ⟨src,smooth,_,_,_,row⟩:=gauge (Φ z) hz
    exact (original_tensor_in_one_written_ambient_room_equals_its_literal_physical_pullback_in_every_pair_of_source_vectors H.g _ X _ smooth src v (1,0)).trans (row v)
  have per(b)(hb:b∈D)(t:ℝ):((t+T,b)∈Good ↔ (t,b)∈Good):=by
    have move:= (big b.1 hb.1 b.2 hb.2 t).2.2
    constructor
    · intro h v;exact (move v (1,0)).1.symm.trans (h v)
    · intro h v;exact (move v (1,0)).1.trans (h v)
  obtain ⟨D',doo,dy,sub,all⟩:=a_real_periodic_property_holding_in_an_open_room_at_every_point_of_the_fundamental_axis_holds_on_one_fixed_open_transverse_room_for_all_real_times T tp b₀ D (isOpen_Ioo.prod oo) at0 Good (fun t _=>near t) per
  obtain ⟨R,hr,B,hb,rect⟩:=mem_nhds_prod_iff.mp (doo.mem_nhds dy)
  obtain ⟨δ₁,d1,dr⟩:=Metric.mem_nhds_iff.mp hr
  obtain ⟨B',bs,bo,by'⟩:=_root_.mem_nhds_iff.mp hb
  let δ:=min δ₁ η
  have dp:0<δ:=lt_min d1 ep
  have small(r)(hr':r∈Ioo (-δ) δ):r∈R:=dr (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ..)) hr'.1,hr'.2.trans_le (min_le_left ..)⟩)
  have re(r)(hr':r∈Ioo (-δ) δ):r∈Ioo (-η) η:=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ..)) hr'.1,hr'.2.trans_le (min_le_right ..)⟩
  have so:B'⊆O:=by
    intro b h
    have rt:(0:ℝ)∈R:=mem_of_mem_nhds hr
    have pair:((0:ℝ),b)∈D':=rect (show ((0:ℝ),b)∈R×ˢB from ⟨rt,bs h⟩)
    exact (sub pair).2
  refine ⟨B',bo,by',so,δ,dp,min_le_right ..,?_,?_⟩
  · exact the_same_open_periodic_physical_Gaussian_room_has_the_whole_original_electrovac_PDE_at_its_axis_and_on_the_signed_sides_at_every_logarithmic_time H X T s δ dp B' bo (fun r hr' b h=>big r (re r hr') b (so h))
  · exact fun r hr' b h t=>all (r,b) (rect ⟨small r hr',bs h⟩) t

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_tensor_in_one_written_ambient_room_equals_its_literal_physical_pullback_in_every_pair_of_source_vectors
#print axioms EMClassification.C30RSeatEnds.the_actual_normal_column_of_one_true_signed_periodic_Gaussian_half_equals_the_original_clock_on_a_fixed_radial_and_angular_neighborhood_at_all_real_times
